import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2
import Mathlib

-- Credit: @mattdax

/-
# Replacing the clipped weights on the two composites

The full generalized von Mangoldt weight is nonnegative.
It vanishes when there are more distinct factors than its order.
A uniform sieve majorant on pairs pays for the third differences
on both sides. After k additional integrations, the truncation
error decays geometrically up to a polynomial factor. Constants
are uniform in k. Thresholds for x are allowed to depend on k.
The finite sieve uses parts of Erdos912 R2 H1 by @nnkostov.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos912.erdos_912.R2.H1.lean
-/

section
section

namespace ShiftedPrimeBrun
open Finset Filter Real
open scoped BigOperators
noncomputable section
open scoped ArithmeticFunction.vonMangoldt

lemma log_factorial_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (Nat.zero_le n)]
    exact add_comm _ _

lemma log_factorial_eq_vonMangoldt_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hi'.1, (Nat.le_of_dvd hi'.1 hd).trans hi'.2⟩, hd⟩
      · exact fun ⟨_, hd⟩ => ⟨hd, hi'.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

def mangoldtSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

lemma mangoldtSum_bounds {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ mangoldtSum n ∧ mangoldtSum n ≤ log (n : ℝ) + 7 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) * log (n : ℝ) - n ≤ log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
    linarith [log_natCast_nonneg n]
  have h₂ : log (n.factorial : ℝ) ≤ (n : ℝ) * log (n : ℝ) := by
    rw [log_factorial_eq_sum]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 n, log (n : ℝ) := sum_le_sum fun d hd =>
        log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1) (by exact_mod_cast (mem_Ioc.mp hd).2)
      _ = _ := by simp
  have hψ : ∑ d ∈ Ioc 0 n, Λ d ≤ 7 * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simp only [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hnR.le)
  have he : (n : ℝ) * mangoldtSum n = ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d) := by
    rw [mangoldtSum, mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hl : log (n.factorial : ℝ) ≤ (n : ℝ) * mangoldtSum n := by
    rw [he, log_factorial_eq_vonMangoldt_sum]
    exact sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hu : (n : ℝ) * mangoldtSum n ≤ log (n.factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
    rw [he, log_factorial_eq_vonMangoldt_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have hdpos := (mem_Ioc.mp hd).1
    rw [div_le_iff₀ (by exact_mod_cast hdpos)]
    have h := (Nat.lt_mul_div_succ n hdpos).le
    exact_mod_cast (by simpa [mul_comm] using h : n ≤ (n / d + 1) * d)
  constructor <;> apply le_of_mul_le_mul_left _ hnR <;> linarith

lemma mangoldtSum_exp_bounds {T : ℝ} (hT : 0 ≤ T) :
    T - 2 ≤ mangoldtSum ⌊exp T⌋₊ ∧ mangoldtSum ⌊exp T⌋₊ ≤ T + 7 := by
  let n := ⌊exp T⌋₊
  have hn : 0 < n := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp hT)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog₁ : log (n : ℝ) ≤ T :=
    (log_le_iff_le_exp hnp).2 (Nat.floor_le (exp_pos _).le)
  have hlog₂ : T ≤ log (n : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (exp T)
    change exp T < (n : ℝ) + 1 at h
    have h' : (n : ℝ) + 1 ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hh := log_le_log (exp_pos _) (h.le.trans h')
    rw [log_exp, log_mul (by norm_num) hnp.ne'] at hh
    linarith [log_two_lt_d9]
  obtain ⟨hl, hu⟩ := mangoldtSum_bounds hn
  exact ⟨by linarith, by linarith⟩

lemma weighted_window {s : Finset ℕ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ A < log (p : ℝ) ∧ log (p : ℝ) ≤ B) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ≤ B - A + 10 := by
  let lo := Ioc 0 ⌊exp A⌋₊
  let hi := Ioc 0 ⌊exp B⌋₊
  have hsub : lo ⊆ hi := Ioc_subset_Ioc_right (Nat.floor_mono (exp_le_exp.mpr hAB))
  have hs' : s ⊆ hi \ lo := by
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := hs p hp
    have hpr' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, ?_⟩, ?_⟩
    · exact (Nat.le_floor_iff (exp_pos _).le).mpr ((log_le_iff_le_exp hpr').mp hhi)
    · intro hp'
      exact (not_le.mpr hlo) ((log_le_iff_le_exp hpr').mpr
        ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Ioc.mp hp').2))
  have h₁ : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ≤ ∑ d ∈ hi \ lo, Λ d / (d : ℝ) := by
    have he : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) = ∑ p ∈ s, Λ p / (p : ℝ) := by
      exact sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (hs p hp).1]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg hs' (fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
  have h₂ := sum_sdiff (f := fun d : ℕ => Λ d / (d : ℝ)) hsub
  change (∑ d ∈ hi \ lo, Λ d / (d : ℝ)) + mangoldtSum ⌊exp A⌋₊ = mangoldtSum ⌊exp B⌋₊ at h₂
  linarith [(mangoldtSum_exp_bounds hA).1, (mangoldtSum_exp_bounds (hA.trans hAB)).2]
end
end ShiftedPrimeBrun
end

namespace TwinUpper
open Finset Filter Asymptotics
open scoped BigOperators Topology

lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : α → β) {f : α → ℝ} {g : β → ℝ}
    (hmaps : ∀ a ∈ s, e a ∈ t)
    (hinj : Set.InjOn e (s : Set α))
    (hle : ∀ a ∈ s, f a ≤ g (e a))
    (hnn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun b hb _ => hnn b hb)

lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq h =>
    Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr h)) fun p hp =>
      (hS p hp).squarefree

def omegaD (d p : ℕ) : ℕ := if p ∣ d then 1 else 2

def gD (d q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, omegaD d p

noncomputable def rhoD (d q : ℕ) : ℝ := (gD d q : ℝ) / (q : ℝ)

noncomputable def hD (d k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ))

noncomputable def weightW (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))

lemma omegaD_pos (d p : ℕ) : 0 < omegaD d p := by
  unfold omegaD; split_ifs <;> norm_num

lemma omegaD_le_two (d p : ℕ) : omegaD d p ≤ 2 := by
  unfold omegaD; split_ifs <;> norm_num

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)]
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p)

lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_ne_zero ha hb, not_false_eq_true,
    and_true]
  refine ⟨fun ⟨hp, hpd⟩ => ?_, ?_⟩
  · have hmul : p ∣ a * b := hpd.trans (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, hpa, -⟩ | ⟨hp, hpb, -⟩)
    · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, hpb.trans (Nat.dvd_lcm_right a b)⟩

lemma gD_one (d : ℕ) : gD d 1 = 1 := by
  simp [gD]

lemma gD_prime {d p : ℕ} (hp : p.Prime) : gD d p = omegaD d p := by
  simp [gD, hp.primeFactors]

lemma gD_pos (d q : ℕ) : 0 < gD d q := by
  unfold gD
  exact Finset.prod_pos fun p _ => omegaD_pos d p

lemma gD_mul_coprime {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    gD d (a * b) = gD d a * gD d b := by
  unfold gD
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

lemma gD_lcm_mul_gcd {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gD d (Nat.lcm a b) * gD d (Nat.gcd a b) = gD d a * gD d b := by
  unfold gD
  rw [primeFactors_lcm_eq ha hb, Nat.primeFactors_gcd ha hb]
  exact Finset.prod_union_inter

lemma gD_le_card_divisors {d q : ℕ} (hq : q ≠ 0) :
    gD d q ≤ q.divisors.card := by
  rw [Nat.card_divisors hq]
  exact Finset.prod_le_prod' fun p hp => (omegaD_le_two d p).trans
    (Nat.succ_le_succ (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (by simpa using hp))))

lemma rhoD_pos {d q : ℕ} (hq : 0 < q) : 0 < rhoD d q := by
  unfold rhoD
  exact div_pos (by exact_mod_cast gD_pos d q) (by exact_mod_cast hq)

lemma rhoD_one (d : ℕ) : rhoD d 1 = 1 := by
  simp [rhoD, gD_one]

lemma rhoD_lcm_eq {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rhoD d (Nat.lcm a b) = rhoD d a * rhoD d b / rhoD d (Nat.gcd a b) := by
  unfold rhoD
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hgl : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hgd : (gD d (Nat.lcm a b) : ℝ) * (gD d (Nat.gcd a b) : ℝ) =
      (gD d a : ℝ) * (gD d b : ℝ) := by
    exact_mod_cast gD_lcm_mul_gcd ha.ne' hb.ne'
  have hg_ne : (gD d (Nat.gcd a b) : ℝ) ≠ 0 := by exact_mod_cast (gD_pos d _).ne'
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hgcd_ne : (Nat.gcd a b : ℝ) ≠ 0 := by positivity
  have hlcm_ne : (Nat.lcm a b : ℝ) ≠ 0 := by positivity
  field_simp
  calc (gD d (Nat.lcm a b) : ℝ) * (a : ℝ) * (b : ℝ) * (gD d (Nat.gcd a b) : ℝ)
      = ((gD d (Nat.lcm a b) : ℝ) * (gD d (Nat.gcd a b) : ℝ)) * ((a : ℝ) * (b : ℝ)) := by ring
    _ = ((gD d a : ℝ) * (gD d b : ℝ)) * ((Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ)) := by
        rw [hgd, hgl]
    _ = (Nat.lcm a b : ℝ) * (gD d a : ℝ) * (gD d b : ℝ) * (Nat.gcd a b : ℝ) := by ring

lemma hD_factor_pos {d p : ℕ} (hd : 2 ∣ d) (hp : p.Prime) :
    0 < (((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ)) := by
  have hω_pos : (0 : ℝ) < omegaD d p := by exact_mod_cast omegaD_pos d p
  refine div_pos ?_ hω_pos
  rcases eq_or_ne p 2 with rfl | hp2
  · have h2 : omegaD d 2 = 1 := by simp [omegaD, hd]
    rw [h2]; norm_num
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hω2 : omegaD d p ≤ 2 := omegaD_le_two d p
    have : (omegaD d p : ℝ) ≤ 2 := by exact_mod_cast hω2
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith

lemma hD_pos {d k : ℕ} (hd : 2 ∣ d) : 0 < hD d k := by
  unfold hD
  exact Finset.prod_pos fun p hp => hD_factor_pos hd (Nat.prime_of_mem_primeFactors hp)

lemma hD_mul_coprime {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    hD d (a * b) = hD d a * hD d b := by
  unfold hD
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

lemma sum_hD_divisors {d q : ℕ} (hq : Squarefree q) :
    ∑ k ∈ q.divisors, hD d k = (rhoD d q)⁻¹ := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hq,
    Nat.sum_divisors_filter_squarefree hq.ne_zero, Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors,
    Finset.sum_congr rfl fun (t : Finset ℕ) ht => show hD d t.val.prod = ∏ p ∈ t, ((p : ℝ) - omegaD d p) / omegaD d p
      by rw [Finset.prod_val, hD]; erw [Nat.primeFactors_prod fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 ht hp)],
    ← Finset.prod_one_add, rhoD, gD, inv_div]
  conv_rhs => arg 1; rw [← Nat.prod_primeFactors_of_squarefree hq]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have : (omegaD d p : ℝ) ≠ 0 := by exact_mod_cast (omegaD_pos d p).ne'
  field_simp
  ring

def sqfreeUpTo (R : ℕ) : Finset ℕ := (Finset.Icc 1 R).filter Squarefree

noncomputable def selbergS (d R : ℕ) : ℝ := ∑ k ∈ sqfreeUpTo R, (hD d k)⁻¹

noncomputable def selbergLambda (d R r : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * rhoD d r) *
    ∑ k ∈ (sqfreeUpTo R).filter (fun k => r ∣ k), (hD d k)⁻¹

lemma one_mem_sqfreeUpTo {R : ℕ} (hR : 1 ≤ R) : 1 ∈ sqfreeUpTo R := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one⟩

lemma selbergS_pos {d R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) : 0 < selbergS d R := by
  unfold selbergS
  refine Finset.sum_pos' (fun k _ => inv_nonneg.mpr (hD_pos hd).le) ?_
  exact ⟨1, one_mem_sqfreeUpTo hR, inv_pos.mpr (hD_pos hd)⟩

lemma selbergLambda_one {d R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) : selbergLambda d R 1 = 1 := by
  unfold selbergLambda
  rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, rhoD_one, mul_one]
  have hf : (sqfreeUpTo R).filter (fun k => 1 ∣ k) = sqfreeUpTo R := by
    ext k; simp
  rw [hf]
  change 1 / selbergS d R * selbergS d R = 1
  exact div_mul_cancel₀ 1 (selbergS_pos hd hR).ne'

lemma sqfree_coprime_div {m k : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    k.Coprime (m / k) :=
  Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hkm])

lemma moebius_sum_divisors_filter {m k : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    ∑ r ∈ m.divisors.filter (fun r => k ∣ r), ((ArithmeticFunction.moebius r : ℤ) : ℝ) =
      if m = k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) else 0 := by
  have hk_pos : 0 < k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hkm; exact absurd hkm hm.ne_zero
    · exact Nat.pos_of_ne_zero hk0
  have hcop := sqfree_coprime_div hm hkm
  have hsum_z : ∑ r ∈ m.divisors.filter (fun r => k ∣ r), (ArithmeticFunction.moebius r : ℤ) =
      (ArithmeticFunction.moebius k : ℤ) *
        ∑ u ∈ (m / k).divisors, (ArithmeticFunction.moebius u : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun r _ => r / k) (fun u _ => k * u) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr
      have hdiv_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hkm) hk_pos
      have hdvd_k : r / k ∣ m / k := by
        have hmul_dvd : k * (r / k) ∣ k * (m / k) := by
          rw [Nat.mul_div_cancel' hr.2, Nat.mul_div_cancel' hkm]
          exact hr.1.1
        exact (Nat.mul_dvd_mul_iff_left hk_pos).mp hmul_dvd
      exact Nat.mem_divisors.mpr ⟨hdvd_k, hdiv_pos.ne'⟩
    · intro u hu
      simp only [Nat.mem_divisors] at hu
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm.ne_zero⟩, dvd_mul_right k u⟩
      rw [← Nat.mul_div_cancel' hkm]
      exact mul_dvd_mul_left k hu.1
    · intro r hr
      have hkr := (Finset.mem_filter.mp hr).2
      exact Nat.mul_div_cancel' hkr
    · intro u _
      exact Nat.mul_div_cancel_left u hk_pos
    · intro r hr
      have hrm := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
      have hkr := (Finset.mem_filter.mp hr).2
      have hdvd_k : r / k ∣ m / k := by
        have hmul_dvd : k * (r / k) ∣ k * (m / k) := by
          rw [Nat.mul_div_cancel' hkr, Nat.mul_div_cancel' hkm]
          exact hrm
        exact (Nat.mul_dvd_mul_iff_left hk_pos).mp hmul_dvd
      have hcop_u : k.Coprime (r / k) := hcop.coprime_dvd_right hdvd_k
      have hmk' : r = k * (r / k) := (Nat.mul_div_cancel' hkr).symm
      conv_lhs => rw [hmk']
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_u]
  have hzeta : ∑ u ∈ (m / k).divisors, (ArithmeticFunction.moebius u : ℤ) = if m = k then 1 else 0 := by
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (m / k) =
        ∑ u ∈ (m / k).divisors, (ArithmeticFunction.moebius u : ℤ) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply]
    rw [← hmul, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    have heq_one : m / k = 1 ↔ m = k := by
      constructor
      · intro h
        rw [← Nat.mul_div_cancel' hkm, h, mul_one]
      · rintro rfl
        exact Nat.div_self hk_pos
    simp [heq_one]
  have hcast : (∑ r ∈ m.divisors.filter (fun r => k ∣ r), ((ArithmeticFunction.moebius r : ℤ) : ℝ)) =
      ((∑ r ∈ m.divisors.filter (fun r => k ∣ r), (ArithmeticFunction.moebius r : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hsum_z, hzeta]
  split_ifs with h <;> simp

lemma selberg_z_eval {d R k : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) (hk : k ∈ sqfreeUpTo R) :
    ∑ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r * rhoD d r =
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (selbergS d R * hD d k) := by
  have hterm : ∀ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r),
      selbergLambda d R r * rhoD d r =
        ∑ m ∈ (sqfreeUpTo R).filter (fun m => r ∣ m),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) := by
    intro r hr
    have hr_sq := (Finset.mem_filter.mp hr).1
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_sq).1).1
    have hrho_ne : rhoD d r ≠ 0 := (rhoD_pos hr_pos).ne'
    have hsimp : selbergLambda d R r * rhoD d r =
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) / selbergS d R *
          ∑ k ∈ (sqfreeUpTo R).filter (fun k => r ∣ k), (hD d k)⁻¹ := by
      unfold selbergLambda
      have hS_ne : selbergS d R ≠ 0 := (selbergS_pos hd hR).ne'
      field_simp
    rw [hsimp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm]
  have hswap :
      ∑ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r),
        ∑ m ∈ (sqfreeUpTo R).filter (fun m => r ∣ m),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) =
      ∑ m ∈ (sqfreeUpTo R).filter (fun m => k ∣ m),
        ∑ r ∈ m.divisors.filter (fun r => k ∣ r),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) := by
    have h1 :
        ∑ r ∈ (sqfreeUpTo R).filter (fun r => k ∣ r),
          ∑ m ∈ (sqfreeUpTo R).filter (fun m => r ∣ m),
            ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) =
        ∑ r ∈ sqfreeUpTo R, ∑ m ∈ sqfreeUpTo R,
          if k ∣ r then if r ∣ m then
            ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hkr
      · rw [Finset.sum_filter]
      · simp
    rw [h1, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hm_sq := (Finset.mem_filter.mp hm).2
    by_cases hkm : k ∣ m
    · rw [if_pos hkm]
      have hset :
          ∑ r ∈ sqfreeUpTo R,
            (if k ∣ r then if r ∣ m then
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0 else 0) =
          ∑ r ∈ m.divisors.filter (fun r => k ∣ r),
            ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) := by
        have hpt : ∀ r ∈ sqfreeUpTo R,
            (if k ∣ r then if r ∣ m then
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0 else 0) =
            (if k ∣ r ∧ r ∣ m then
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) else 0) :=
          fun r _ => by split_ifs <;> tauto
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ => r) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
        · intro r hr
          obtain ⟨_, hkr, hrm⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrm, hm_sq.ne_zero⟩, hkr⟩
        · intro r hr
          obtain ⟨hr_div, hkr⟩ := Finset.mem_filter.mp hr
          have hrd : r ∣ m := Nat.dvd_of_mem_divisors hr_div
          have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr_div
          have hr_le : r ≤ R := (Nat.le_of_dvd hm_icc.1 hrd).trans hm_icc.2
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hm_sq.squarefree_of_dvd hrd⟩, hkr, hrd⟩, rfl⟩
      exact hset
    · rw [if_neg hkm]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hkr hrm
      · exact absurd (hkr.trans hrm) hkm
      · rfl
      · rfl
  rw [hswap]
  have hinner : ∀ m ∈ (sqfreeUpTo R).filter (fun m => k ∣ m),
      ∑ r ∈ m.divisors.filter (fun r => k ∣ r),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * hD d m) =
      if m = k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (selbergS d R * hD d k) else 0 := by
    intro m hm
    obtain ⟨hm_sqf, hkm⟩ := Finset.mem_filter.mp hm
    have hm_sq := (Finset.mem_filter.mp hm_sqf).2
    rw [← Finset.sum_div, moebius_sum_divisors_filter hm_sq hkm]
    split_ifs with hmk
    · rw [hmk]
    · simp
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_filter.mpr ⟨hk, dvd_refl k⟩)]

lemma selberg_quad_eq {d R : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R) :
    ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
      selbergLambda d R r₁ * selbergLambda d R r₂ * rhoD d (Nat.lcm r₁ r₂) = (selbergS d R)⁻¹ := by
  have hstep1 :
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        selbergLambda d R r₁ * selbergLambda d R r₂ * rhoD d (Nat.lcm r₁ r₂) =
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R, ∑ k ∈ sqfreeUpTo R,
        (if k ∣ r₁ ∧ k ∣ r₂ then
          hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
        else 0) := by
    refine Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have hr1_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
    have hr1_sq := (Finset.mem_filter.mp hr₁).2
    have hr2_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
    have hg_sq : Squarefree (Nat.gcd r₁ r₂) := hr1_sq.squarefree_of_dvd (Nat.gcd_dvd_left r₁ r₂)
    have hdiv_sum :
        (rhoD d (Nat.gcd r₁ r₂))⁻¹ = ∑ k ∈ sqfreeUpTo R, if k ∣ r₁ ∧ k ∣ r₂ then hD d k else 0 := by
      rw [← sum_hD_divisors hg_sq, ← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
      · intro k hk
        have hkd := Nat.dvd_of_mem_divisors hk
        have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
        have hkg : k ≤ Nat.gcd r₁ r₂ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left r₂ hr1_icc.1) hkd
        have hkR : k ≤ R := hkg.trans ((Nat.gcd_le_left r₂ hr1_icc.1).trans hr1_icc.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk_pos, hkR⟩, hg_sq.squarefree_of_dvd hkd⟩,
          Nat.dvd_gcd_iff.mp hkd⟩
      · intro k hk
        obtain ⟨_, hkr₁, hkr₂⟩ := Finset.mem_filter.mp hk
        exact ⟨k, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hkr₁ hkr₂, hg_sq.ne_zero⟩, rfl⟩
    rw [rhoD_lcm_eq hr1_icc.1 hr2_icc.1, div_eq_mul_inv, hdiv_sum]
    have hmul1 : selbergLambda d R r₁ * selbergLambda d R r₂ *
        (rhoD d r₁ * rhoD d r₂ * ∑ k ∈ sqfreeUpTo R, if k ∣ r₁ ∧ k ∣ r₂ then hD d k else 0) =
        ((selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)) *
          ∑ k ∈ sqfreeUpTo R, if k ∣ r₁ ∧ k ∣ r₂ then hD d k else 0 := by ring
    rw [hmul1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hstep1]
  have hswap1 :
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R, ∑ k ∈ sqfreeUpTo R,
        (if k ∣ r₁ ∧ k ∣ r₂ then
          hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
        else 0) =
      ∑ k ∈ sqfreeUpTo R, hD d k *
        (∑ r₁ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₁ * rhoD d r₁) *
        (∑ r₂ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₂ * rhoD d r₂) := by
    calc _ = ∑ r₁ ∈ sqfreeUpTo R, ∑ k ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          (if k ∣ r₁ ∧ k ∣ r₂ then
            hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
          else 0) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ sqfreeUpTo R, ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          (if k ∣ r₁ ∧ k ∣ r₂ then
            hD d k * (selbergLambda d R r₁ * rhoD d r₁) * (selbergLambda d R r₂ * rhoD d r₂)
          else 0) := Finset.sum_comm
      _ = ∑ k ∈ sqfreeUpTo R, hD d k *
            (∑ r₁ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₁ * rhoD d r₁) *
            (∑ r₂ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₂ * rhoD d r₂) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          symm
          rw [Finset.sum_filter]
          rw [show hD d k * (∑ a ∈ sqfreeUpTo R, if k ∣ a then selbergLambda d R a * rhoD d a else 0) =
              ∑ a ∈ sqfreeUpTo R, hD d k * (if k ∣ a then selbergLambda d R a * rhoD d a else 0) by
            rw [Finset.mul_sum]]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          by_cases hk1 : k ∣ r₁ <;> by_cases hk2 : k ∣ r₂ <;> simp [hk1, hk2]
  rw [hswap1]
  have hterm_k : ∀ k ∈ sqfreeUpTo R,
      hD d k * (∑ r₁ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₁ * rhoD d r₁) *
        (∑ r₂ ∈ (sqfreeUpTo R).filter (fun r => k ∣ r), selbergLambda d R r₂ * rhoD d r₂) =
      (hD d k)⁻¹ / (selbergS d R) ^ 2 := by
    intro k hk
    rw [selberg_z_eval hd hR hk]
    have hk_sq := (Finset.mem_filter.mp hk).2
    have hμ2 : ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hk_sq
    have hS_ne : selbergS d R ≠ 0 := (selbergS_pos hd hR).ne'
    have hh_ne : hD d k ≠ 0 := (hD_pos hd).ne'
    calc hD d k * (((ArithmeticFunction.moebius k : ℤ) : ℝ) / (selbergS d R * hD d k)) *
          (((ArithmeticFunction.moebius k : ℤ) : ℝ) / (selbergS d R * hD d k))
        = ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 * hD d k /
            ((selbergS d R) ^ 2 * (hD d k) ^ 2) := by ring
      _ = 1 * hD d k / ((selbergS d R) ^ 2 * (hD d k) ^ 2) := by rw [hμ2]
      _ = (hD d k)⁻¹ / (selbergS d R) ^ 2 := by field_simp
  rw [Finset.sum_congr rfl hterm_k, ← Finset.sum_div]
  change selbergS d R / (selbergS d R) ^ 2 = (selbergS d R)⁻¹
  have hS_ne : selbergS d R ≠ 0 := (selbergS_pos hd hR).ne'
  field_simp

lemma inv_rho_mul_hD_eq_sum_inv {d r : ℕ} (hd : 2 ∣ d) (hr : Squarefree r) :
    (rhoD d r * hD d r)⁻¹ = ∑ v ∈ r.divisors, (hD d v)⁻¹ := by
  rw [mul_inv, ← sum_hD_divisors hr, Finset.sum_mul, ← Nat.sum_div_divisors]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hud := Nat.dvd_of_mem_divisors hu
  have h0 := Nat.pos_of_mem_divisors hu
  rw [show hD d r = hD d u * hD d (r / u) by
    conv_lhs => rw [← Nat.mul_div_cancel' hud]
    exact hD_mul_coprime h0.ne' (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr.ne_zero) hud)
      h0).ne' (sqfree_coprime_div hr hud)]
  have h1 : hD d u ≠ 0 := (hD_pos hd).ne'
  have h2 : hD d (r / u) ≠ 0 := (hD_pos hd).ne'
  field_simp

lemma abs_selbergLambda_le_one {d R r : ℕ} (hd : 2 ∣ d) (hR : 1 ≤ R)
    (hr : r ∈ sqfreeUpTo R) : |selbergLambda d R r| ≤ 1 := by
  have hr_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
  have hr_sq := (Finset.mem_filter.mp hr).2
  have hS_pos : 0 < selbergS d R := selbergS_pos hd hR
  have hrho_pos : 0 < rhoD d r := rhoD_pos hr_icc.1
  have hh_pos : 0 < hD d r := hD_pos hd
  let T := (sqfreeUpTo (R / r)).filter (fun t => r.Coprime t)
  have hsplit_sum :
      ∑ k ∈ (sqfreeUpTo R).filter (fun k => r ∣ k), (hD d k)⁻¹ =
        (hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k / r) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk_sqf, hrk⟩ := Finset.mem_filter.mp hk
      have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_sqf).1
      have hk_sq := (Finset.mem_filter.mp hk_sqf).2
      have hcop := sqfree_coprime_div hk_sq hrk
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hcop⟩
      · exact Nat.div_pos (Nat.le_of_dvd hk_icc.1 hrk) hr_icc.1
      · exact Nat.div_le_div_right hk_icc.2
      · exact hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hrk)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro t ht
      obtain ⟨ht_sqf, hcop⟩ := Finset.mem_filter.mp ht
      have ht_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht_sqf).1
      have ht_sq := (Finset.mem_filter.mp ht_sqf).2
      refine ⟨r * t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
        dvd_mul_right r t⟩, Nat.mul_div_cancel_left t hr_icc.1⟩
      · exact Nat.mul_pos hr_icc.1 ht_icc.1
      · calc r * t ≤ r * (R / r) := Nat.mul_le_mul_left r ht_icc.2
          _ ≤ R := Nat.mul_div_le R r
      · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hr_sq, ht_sq⟩
    · intro k hk
      obtain ⟨hk_sqf, hrk⟩ := Finset.mem_filter.mp hk
      have hk_sq := (Finset.mem_filter.mp hk_sqf).2
      have hcop := (sqfree_coprime_div hk_sq hrk).symm
      have hdiv_pos : 0 < k / r :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk_sq.ne_zero) hrk) hr_icc.1
      have hr_ne : r ≠ 0 := by omega
      have hmul : hD d k = hD d r * hD d (k / r) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hrk]
        exact hD_mul_coprime hr_ne hdiv_pos.ne' hcop.symm
      rw [hmul, mul_inv]
  have hprod_le : (∑ v ∈ r.divisors, (hD d v)⁻¹) * ∑ t ∈ T, (hD d t)⁻¹ ≤ selbergS d R := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    unfold selbergS
    refine sum_le_sum_of_injOn (fun vt => vt.1 * vt.2) ?_ ?_ ?_ fun x _ =>
      inv_nonneg.mpr (hD_pos hd).le
    · rintro ⟨v, t⟩ hvt
      obtain ⟨hv, ht⟩ := Finset.mem_product.mp hvt
      obtain ⟨ht_sqf, hcop_rt⟩ := Finset.mem_filter.mp ht
      have ht_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht_sqf).1
      have ht_sq := (Finset.mem_filter.mp ht_sqf).2
      have hvr := Nat.dvd_of_mem_divisors hv
      have hv_pos := Nat.pos_of_mem_divisors hv
      have hv_sq := hr_sq.squarefree_of_dvd hvr
      have hcop_vt := hcop_rt.coprime_dvd_left hvr
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mul_pos hv_pos ht_icc.1
      · calc v * t ≤ r * (R / r) := Nat.mul_le_mul (Nat.le_of_dvd hr_icc.1 hvr) ht_icc.2
          _ ≤ R := Nat.mul_div_le R r
      · exact Nat.squarefree_mul_iff.mpr ⟨hcop_vt, hv_sq, ht_sq⟩
    · rintro ⟨v₁, t₁⟩ hv1 ⟨v₂, t₂⟩ hv2 heq
      obtain ⟨hv1', ht1'⟩ := Finset.mem_product.mp hv1
      obtain ⟨hv2', ht2'⟩ := Finset.mem_product.mp hv2
      have hvr1 := Nat.dvd_of_mem_divisors hv1'
      have hvr2 := Nat.dvd_of_mem_divisors hv2'
      have hv1_pos := Nat.pos_of_mem_divisors hv1'
      have hcop1 := (Finset.mem_filter.mp ht1').2
      have hcop2 := (Finset.mem_filter.mp ht2').2
      have hgcd1 : Nat.gcd (v₁ * t₁) r = v₁ := by
        refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right v₁ t₁) hvr1)
        exact (hcop1.coprime_dvd_left (Nat.gcd_dvd_right (v₁ * t₁) r)).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_left (v₁ * t₁) r)
      have hgcd2 : Nat.gcd (v₂ * t₂) r = v₂ := by
        refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right v₂ t₂) hvr2)
        exact (hcop2.coprime_dvd_left (Nat.gcd_dvd_right (v₂ * t₂) r)).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_left (v₂ * t₂) r)
      have heq' : v₁ * t₁ = v₂ * t₂ := heq
      have hv_eq : v₁ = v₂ := by rw [← hgcd1, ← hgcd2, heq']
      have ht_eq : t₁ = t₂ := by
        rw [← hv_eq] at heq'
        exact Nat.mul_left_cancel hv1_pos heq'
      exact Prod.ext hv_eq ht_eq
    · rintro ⟨v, t⟩ hvt
      obtain ⟨hv, ht⟩ := Finset.mem_product.mp hvt
      have hv_pos := Nat.pos_of_mem_divisors hv
      have ht_pos : 0 < t := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
      have hcop_vt := (Finset.mem_filter.mp ht).2.coprime_dvd_left (Nat.dvd_of_mem_divisors hv)
      rw [hD_mul_coprime hv_pos.ne' ht_pos.ne' hcop_vt, mul_inv]
  unfold selbergLambda
  rw [hsplit_sum, abs_mul]
  have hμ_le : |((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤ 1 := by
    have : |(ArithmeticFunction.moebius r : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    exact_mod_cast this
  have hS_pos' : 0 ≤ (selbergS d R * rhoD d r)⁻¹ := by positivity
  have hsum_nn : 0 ≤ (hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr hh_pos.le) (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (hD_pos hd).le)
  calc |((ArithmeticFunction.moebius r : ℤ) : ℝ) / (selbergS d R * rhoD d r)| *
        |(hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹|
      = |((ArithmeticFunction.moebius r : ℤ) : ℝ)| / (selbergS d R * rhoD d r) *
          ((hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹) := by
          rw [abs_div, abs_of_pos (mul_pos hS_pos hrho_pos), abs_of_nonneg hsum_nn]
    _ ≤ 1 / (selbergS d R * rhoD d r) * ((hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹) := by
          gcongr
    _ = ((rhoD d r * hD d r)⁻¹ * ∑ t ∈ T, (hD d t)⁻¹) / selbergS d R := by ring
    _ = ((∑ v ∈ r.divisors, (hD d v)⁻¹) * ∑ t ∈ T, (hD d t)⁻¹) / selbergS d R := by
          rw [inv_rho_mul_hD_eq_sum_inv hd hr_sq]
    _ ≤ selbergS d R / selbergS d R := div_le_div_of_nonneg_right hprod_le hS_pos.le
    _ = 1 := div_self hS_pos.ne'

lemma harmonic_le_log_add_one (R : ℕ) :
    ∑ a ∈ Finset.Icc 1 R, (1 : ℝ) / (a : ℝ) ≤ Real.log R + 1 := by
  have := harmonic_le_one_add_log R
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [add_comm] using this

lemma sum_divisors_card_le (R : ℕ) (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc 1 R, (r.divisors.card : ℝ) ≤ (R : ℝ) * (Real.log R + 1) := by
  have hswap : ∑ r ∈ Finset.Icc 1 R, (r.divisors.card : ℝ) =
      ∑ a ∈ Finset.Icc 1 R, (((Finset.Icc 1 R).filter (fun r => a ∣ r)).card : ℝ) := by
    have h1 : ∀ r ∈ Finset.Icc 1 R, (r.divisors.card : ℝ) =
        ∑ a ∈ Finset.Icc 1 R, if a ∣ r then (1 : ℝ) else 0 := by
      intro r hr
      have hr_icc := Finset.mem_Icc.mp hr
      rw [← Finset.sum_filter]
      have hcard : r.divisors.card = ((Finset.Icc 1 R).filter (fun a => a ∣ r)).card := by
        refine congrArg Finset.card ?_
        ext a
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨har, hr0⟩
          have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => by subst h; simp at har; omega)
          exact ⟨⟨ha_pos, (Nat.le_of_dvd hr_icc.1 har).trans hr_icc.2⟩, har⟩
        · rintro ⟨_, har⟩
          exact ⟨har, by omega⟩
      simp [hcard]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [hswap]
  have hmult : ∀ a ∈ Finset.Icc 1 R,
      (((Finset.Icc 1 R).filter (fun r => a ∣ r)).card : ℝ) ≤ (R : ℝ) / (a : ℝ) := by
    intro a ha
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have hle : ((Finset.Icc 1 R).filter (fun r => a ∣ r)).card ≤ (Finset.Icc 1 (R / a)).card := by
      refine Finset.card_le_card_of_injOn (fun r => r / a) ?_ ?_
      · intro r hr
        obtain ⟨hr_icc, har⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
        have hr_icc' := Finset.mem_Icc.mp hr_icc
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hr_icc'.1 har) ha_pos, Nat.div_le_div_right hr_icc'.2⟩)
      · intro r₁ hr₁ r₂ hr₂ heq
        have heq' : r₁ / a = r₂ / a := heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
        have h1_mul := Nat.mul_div_cancel' h1
        have h2_mul := Nat.mul_div_cancel' h2
        rw [← h1_mul, ← h2_mul, heq']
    have hcard : (Finset.Icc 1 (R / a)).card = R / a := by simp
    have hle' : ((Finset.Icc 1 R).filter (fun r => a ∣ r)).card ≤ R / a := hle.trans_eq hcard
    calc (((Finset.Icc 1 R).filter (fun r => a ∣ r)).card : ℝ) ≤ ((R / a : ℕ) : ℝ) := by
          exact_mod_cast hle'
      _ ≤ (R : ℝ) / (a : ℝ) := Nat.cast_div_le
  calc ∑ a ∈ Finset.Icc 1 R, (((Finset.Icc 1 R).filter (fun r => a ∣ r)).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 R, (R : ℝ) / (a : ℝ) := Finset.sum_le_sum hmult
    _ = (R : ℝ) * ∑ a ∈ Finset.Icc 1 R, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (R : ℝ) * (Real.log R + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log_add_one R) (by positivity)

lemma log_le_harmonic (M : ℕ) (hM : 1 ≤ M) :
    Real.log M ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
  have := log_add_one_le_harmonic M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  exact (Real.log_le_log (by positivity) (Nat.cast_le.2 M.le_succ)).trans (by simpa using this)

lemma geom_sum_prime_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ e ∈ Finset.range K, (1 : ℝ) / (p : ℝ) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ p))
    (inv_lt_one_of_one_lt₀ hp1)
  rw [← Finset.range_eq_Ico] at h
  calc ∑ e ∈ Finset.range K, (1 : ℝ) / (p : ℝ) ^ e = ∑ i ∈ Finset.range K, ((p : ℝ)⁻¹) ^ i := by
        simp [inv_pow]
    _ ≤ _ := h
    _ = _ := by rw [pow_zero]; field_simp

lemma exp_lt_of_prime_pow_le {p e M : ℕ} (hp : p.Prime) (hm : p ^ e ≤ M) :
    e < M + 1 := by
  have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
  have hlt : e < 2 ^ e := Nat.lt_two_pow_self
  omega

lemma prod_prime_pow_factorization_eq {m : ℕ} (hm : 0 < m) (S : Finset ℕ)
    (hS : m.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ m.factorization p = m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  refine (Finset.prod_subset hS fun p _ hp_not => ?_).symm
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, ne_eq, not_not] at hp_not
  rw [hp_not, pow_zero]

lemma rad_fiber_sum_le {d M k : ℕ} (hd : 2 ∣ d) (_hk : Squarefree k) (hcop : k.Coprime d) :
    ∑ ab ∈ ((Finset.Icc 1 M).filter (fun a => a.Coprime d) ×ˢ
        (Finset.Icc 1 M).filter (fun b => b.Coprime d)).filter
          (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = k),
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤ (hD d k)⁻¹ := by
  let E := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).erase (0, 0)
  let F := (Fintype.piFinset (fun _ : k.primeFactors => E))
  have hprod_sum :
      ∑ f ∈ F, ∏ p : k.primeFactors,
        ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).1) * ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).2))) =
      ∏ p : k.primeFactors,
        ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) := by
    exact Finset.sum_prod_piFinset E (fun (p : k.primeFactors) (xy : ℕ × ℕ) =>
      ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))))
  have hsum_le_F :
      ∑ ab ∈ ((Finset.Icc 1 M).filter (fun a => a.Coprime d) ×ˢ
          (Finset.Icc 1 M).filter (fun b => b.Coprime d)).filter
            (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = k),
        (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤
      ∑ f ∈ F, ∏ p : k.primeFactors,
        ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).1) * ((1 : ℝ) / ((p.1 : ℝ) ^ (f p).2))) := by
    have hk : ∀ a b : ℕ, 0 < a → 0 < b → ∏ p ∈ (a * b).primeFactors, p = k →
        k.primeFactors = a.primeFactors ∪ b.primeFactors := fun a b ha hb h => by
      rw [← h, Nat.primeFactors_prod_primeFactors, Nat.primeFactors_mul ha.ne' hb.ne']
    have heq : ∀ a₁ a₂ : ℕ, a₁ ≠ 0 → a₂ ≠ 0 → a₁.primeFactors ⊆ k.primeFactors →
        a₂.primeFactors ⊆ k.primeFactors →
        (∀ p : k.primeFactors, a₁.factorization p = a₂.factorization p) → a₁ = a₂ :=
      fun a₁ a₂ h1 h2 s1 s2 h => Nat.eq_of_factorization_eq h1 h2 fun p => by
        by_cases hp : p ∈ k.primeFactors
        · exact h ⟨p, hp⟩
        · rw [Finsupp.notMem_support_iff.1 fun h' => hp (s1 (by simpa using h')),
            Finsupp.notMem_support_iff.1 fun h' => hp (s2 (by simpa using h'))]
    have hq : ∀ a : ℕ, 0 < a → a.primeFactors ⊆ k.primeFactors →
        (1 : ℝ) / a = ∏ p : k.primeFactors, 1 / (p.1 : ℝ) ^ a.factorization p.1 := fun a ha hs => by
      conv_lhs => rw [← prod_prime_pow_factorization_eq ha _ hs, ← Finset.prod_coe_sort]
      push_cast
      simp
    refine sum_le_sum_of_injOn
      (fun ab (p : k.primeFactors) => (ab.1.factorization p.1, ab.2.factorization p.1))
      ?_ ?_ ?_ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      obtain ⟨⟨⟨⟨ha1, haM⟩, _⟩, ⟨⟨hb1, hbM⟩, _⟩⟩, hrad⟩ := hab
      refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun p => Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · intro h0
        have hp : p.1 ∈ a.primeFactors ∪ b.primeFactors := hk a b ha1 hb1 hrad ▸ p.2
        rcases Finset.mem_union.1 hp with h | h
        · exact Finsupp.mem_support_iff.1 (by simpa using h) (congrArg Prod.fst h0)
        · exact Finsupp.mem_support_iff.1 (by simpa using h) (congrArg Prod.snd h0)
      · have hp_prime := Nat.prime_of_mem_primeFactors p.2
        have hpa : p.1 ^ a.factorization p.1 ≤ M :=
          (Nat.le_of_dvd ha1 (Nat.ordProj_dvd a p.1)).trans haM
        have hpb : p.1 ^ b.factorization p.1 ≤ M :=
          (Nat.le_of_dvd hb1 (Nat.ordProj_dvd b p.1)).trans hbM
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (exp_lt_of_prime_pow_le hp_prime hpa),
          Finset.mem_range.mpr (exp_lt_of_prime_pow_le hp_prime hpb)⟩
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      obtain ⟨⟨⟨⟨ha11, _⟩, _⟩, ⟨⟨hb11, _⟩, _⟩⟩, hrad1⟩ := h1
      obtain ⟨⟨⟨⟨ha21, _⟩, _⟩, ⟨⟨hb21, _⟩, _⟩⟩, hrad2⟩ := h2
      have e1 := hk _ _ ha11 hb11 hrad1
      have e2 := hk _ _ ha21 hb21 hrad2
      exact Prod.ext (heq _ _ (by omega) (by omega) (e1 ▸ Finset.subset_union_left)
        (e2 ▸ Finset.subset_union_left) fun p => congrArg Prod.fst (congrFun he p))
        (heq _ _ (by omega) (by omega) (e1 ▸ Finset.subset_union_right)
        (e2 ▸ Finset.subset_union_right) fun p => congrArg Prod.snd (congrFun he p))
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      obtain ⟨⟨⟨⟨ha1, _⟩, _⟩, ⟨⟨hb1, _⟩, _⟩⟩, hrad⟩ := hab
      have e := hk _ _ ha1 hb1 hrad
      rw [Finset.prod_mul_distrib, ← hq a ha1 (e ▸ Finset.subset_union_left),
        ← hq b hb1 (e ▸ Finset.subset_union_right), one_div_mul_one_div]
  have hfactor_le : ∀ p : k.primeFactors,
      ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) ≤
        (((p.1 : ℝ) - (omegaD d p.1 : ℝ)) / (omegaD d p.1 : ℝ))⁻¹ := by
    intro p
    have hp_prime := Nat.prime_of_mem_primeFactors p.2
    have hpdvd : p.1 ∣ k := Nat.dvd_of_mem_primeFactors p.2
    have hp_ndvd : ¬ p.1 ∣ d := fun h => hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpdvd h)
    have hp2_ne : p.1 ≠ 2 := fun h => hp_ndvd (h ▸ hd)
    have hp3 : 3 ≤ p.1 := by have := hp_prime.two_le; omega
    have hω_eq : omegaD d p.1 = 2 := by simp [omegaD, hp_ndvd]
    have hE_sum :
        ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) =
          (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e) ^ 2 - 1 := by
      have h00 : (0, 0) ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by simp
      have hfull := Finset.sum_erase_add (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
        (fun xy => (1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) h00
      have he00 : ((1 : ℝ) / ((p.1 : ℝ) ^ 0) * ((1 : ℝ) / ((p.1 : ℝ) ^ 0))) = 1 := by norm_num
      have hprod_eq :
          ∑ xy ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
            ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) =
          (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]
      dsimp only [E]
      linarith
    have hgeom := geom_sum_prime_le hp_prime (M + 1)
    have hsq_le : (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e) ^ 2 - 1 ≤
        ((p.1 : ℝ) / ((p.1 : ℝ) - 1)) ^ 2 - 1 := by
      have hnn : 0 ≤ ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith [pow_le_pow_left₀ hnn hgeom 2]
    have hp_real : (3 : ℝ) ≤ p.1 := by exact_mod_cast hp3
    have halg : ((p.1 : ℝ) / ((p.1 : ℝ) - 1)) ^ 2 - 1 ≤
        (((p.1 : ℝ) - (omegaD d p.1 : ℝ)) / (omegaD d p.1 : ℝ))⁻¹ := by
      rw [hω_eq]
      push_cast
      rw [inv_div]
      have hne1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      have hpos2 : (0 : ℝ) < (p.1 : ℝ) - 2 := by linarith
      rw [div_pow, div_sub_one (pow_ne_zero 2 hne1), div_le_div_iff₀ (by positivity) hpos2]
      have hid : 2 * ((p.1 : ℝ) - 1) ^ 2 - ((p.1 : ℝ) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) * ((p.1 : ℝ) - 2) =
          (p.1 : ℝ) := by ring
      linarith
    exact hE_sum.symm ▸ hsq_le.trans halg
  have hprod_le :
      ∏ p : k.primeFactors,
        ∑ xy ∈ E, ((1 : ℝ) / ((p.1 : ℝ) ^ xy.1) * ((1 : ℝ) / ((p.1 : ℝ) ^ xy.2))) ≤
      (hD d k)⁻¹ := by
    have hle := Finset.prod_le_prod (s := (Finset.univ : Finset k.primeFactors))
      (fun (p : k.primeFactors) _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun (p : k.primeFactors) _ => hfactor_le p)
    have hinv : ∏ p : k.primeFactors,
        (((p.1 : ℝ) - (omegaD d p.1 : ℝ)) / (omegaD d p.1 : ℝ))⁻¹ = (hD d k)⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_coe_sort k.primeFactors
        (fun p => (((p : ℝ) - (omegaD d p : ℝ)) / (omegaD d p : ℝ)))]
      rfl
    exact hle.trans_eq hinv
  exact hsum_le_F.trans (hprod_sum ▸ hprod_le)

lemma harmonic_coprime_lower {d M : ℕ} (hd : 0 < d) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤
      weightW d * ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime d), (1 : ℝ) / (a : ℝ) := by
  let A := (Finset.Icc 1 M).filter (fun a => a.Coprime d)
  let G := Fintype.piFinset (fun _ : d.primeFactors => Finset.range (M + 1))
  have hG_sum :
      (∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p)) *
        (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) =
      ∑ fa ∈ G ×ˢ A,
        (∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (fa.1 p)) * ((1 : ℝ) / (fa.2 : ℝ)) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact (Finset.sum_product' _ _ _).symm
  have hm_decomp : ∀ m ∈ Finset.Icc 1 M,
      let k_d := ∏ p : d.primeFactors, p.1 ^ m.factorization p.1
      k_d ∣ m ∧ (m / k_d) ∈ A ∧
        (∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ m.factorization p.1) *
          ((1 : ℝ) / ((m / k_d : ℕ) : ℝ)) = (1 : ℝ) / (m : ℝ) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmM := (Finset.mem_Icc.mp hm).2
    let k_d := ∏ p : d.primeFactors, p.1 ^ m.factorization p.1
    have hk_dvd : k_d ∣ m := by
      have hsub : Finset.filter (fun p => p ∈ d.primeFactors) m.primeFactors ⊆ m.primeFactors :=
        Finset.filter_subset _ _
      have h1 : k_d = ∏ p ∈ m.primeFactors.filter (fun p => p ∈ d.primeFactors), p ^ m.factorization p := by
        dsimp only [k_d]
        rw [Finset.prod_coe_sort d.primeFactors (fun p => p ^ m.factorization p)]
        refine (Finset.prod_subset_one_on_sdiff (fun p hp => (Finset.mem_filter.mp hp).2) ?_
          fun _ _ => rfl).symm
        intro p hp
        have hp_m : p ∉ m.primeFactors := fun h =>
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨h, (Finset.mem_sdiff.mp hp).1⟩)
        have hf0 : m.factorization p = 0 := by
          by_contra h
          exact hp_m (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr h)
        rw [hf0, pow_zero]
      rw [h1]
      calc _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
        _ = m := by
            have hm_ne : m ≠ 0 := by omega
            have hprod := Nat.prod_factorization_pow_eq_self hm_ne
            rwa [Finsupp.prod, Nat.support_factorization] at hprod
    have hk_pos : 0 < k_d := Finset.prod_pos fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
    have ha_pos : 0 < m / k_d := Nat.div_pos (Nat.le_of_dvd hm1 hk_dvd) hk_pos
    have ha_le : m / k_d ≤ M := (Nat.div_le_self m k_d).trans hmM
    have ha_cop : (m / k_d).Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra h
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (m / k_d) d ≠ 1)
      have hpa := hp_dvd.trans (Nat.gcd_dvd_left _ _)
      have hpd := hp_dvd.trans (Nat.gcd_dvd_right _ _)
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd.ne'⟩
      have hpe_dvd : p ^ m.factorization p ∣ k_d :=
        Finset.dvd_prod_of_mem (fun (x : d.primeFactors) => x.1 ^ m.factorization x.1)
          (Finset.mem_univ ⟨p, hp_mem⟩)
      have hpe1 : p ^ (m.factorization p + 1) ∣ m := by
        have hlhs : p ^ (m.factorization p + 1) = p ^ m.factorization p * p := pow_succ p _
        have hrhs : m = k_d * (m / k_d) := (Nat.mul_div_cancel' hk_dvd).symm
        conv_rhs => rw [hrhs]
        rw [hlhs]
        exact mul_dvd_mul hpe_dvd hpa
      have hm_ne : m ≠ 0 := by omega
      have hcontra := (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hm_ne).mp hpe1
      omega
    refine ⟨hk_dvd, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_cop⟩, ?_⟩
    have hm_eq : (m : ℝ) = (k_d : ℝ) * ((m / k_d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hk_dvd).symm
    rw [hm_eq]
    have hkd_real : (k_d : ℝ) = ∏ p : d.primeFactors, (p.1 : ℝ) ^ m.factorization p.1 := by
      dsimp only [k_d]; push_cast; rfl
    rw [hkd_real]
    simp_rw [one_div]
    rw [Finset.prod_inv_distrib, mul_inv]
  have hsum_le : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤
      ∑ fa ∈ G ×ˢ A,
        (∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (fa.1 p)) * ((1 : ℝ) / (fa.2 : ℝ)) := by
    refine sum_le_sum_of_injOn
      (fun m => (fun p : d.primeFactors => m.factorization p.1,
        m / ∏ p : d.primeFactors, p.1 ^ m.factorization p.1))
      ?_ ?_ ?_ (fun _ _ => by positivity)
    · intro m hm
      obtain ⟨_, haA, _⟩ := hm_decomp m hm
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmM := (Finset.mem_Icc.mp hm).2
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun p => ?_, haA⟩)
      have hp_prime := Nat.prime_of_mem_primeFactors p.2
      have hpe : p.1 ^ m.factorization p.1 ≤ M :=
        (Nat.le_of_dvd hm1 (Nat.ordProj_dvd m p.1)).trans hmM
      exact Finset.mem_range.mpr (exp_lt_of_prime_pow_le hp_prime hpe)
    · intro m₁ hm1 m₂ hm2 heq
      obtain ⟨hd1, _, _⟩ := hm_decomp m₁ hm1
      obtain ⟨hd2, _, _⟩ := hm_decomp m₂ hm2
      have hf_eq := congrArg Prod.fst heq
      have ha_eq := congrArg Prod.snd heq
      dsimp only at hf_eq ha_eq
      have hk_eq : (∏ p : d.primeFactors, p.1 ^ m₁.factorization p.1) =
          ∏ p : d.primeFactors, p.1 ^ m₂.factorization p.1 := by
        refine Finset.prod_congr rfl fun p _ => ?_
        have hfq := congrFun hf_eq p
        rw [hfq]
      calc m₁ = (∏ p : d.primeFactors, p.1 ^ m₁.factorization p.1) *
            (m₁ / ∏ p : d.primeFactors, p.1 ^ m₁.factorization p.1) := (Nat.mul_div_cancel' hd1).symm
        _ = (∏ p : d.primeFactors, p.1 ^ m₂.factorization p.1) *
            (m₂ / ∏ p : d.primeFactors, p.1 ^ m₂.factorization p.1) := congrArg₂ (· * ·) hk_eq ha_eq
        _ = m₂ := Nat.mul_div_cancel' hd2
    · intro m hm
      obtain ⟨_, _, heq⟩ := hm_decomp m hm
      exact le_of_eq heq.symm
  have hG_le : ∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p) ≤ weightW d := by
    have hprod_sum : ∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p) =
        ∏ p : d.primeFactors, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p.1 : ℝ) ^ e :=
      Finset.sum_prod_piFinset (Finset.range (M + 1)) (fun (p : d.primeFactors) (e : ℕ) => (1 : ℝ) / (p.1 : ℝ) ^ e)
    rw [hprod_sum]
    have hle := Finset.prod_le_prod (s := (Finset.univ : Finset d.primeFactors))
      (fun (p : d.primeFactors) _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun (p : d.primeFactors) _ => geom_sum_prime_le (Nat.prime_of_mem_primeFactors p.2) (M + 1))
    unfold weightW
    rw [← Finset.prod_coe_sort d.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact hle
  calc ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)
      ≤ ∑ fa ∈ G ×ˢ A, _ := hsum_le
    _ = (∑ f ∈ G, ∏ p : d.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p)) *
          (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) := hG_sum.symm
    _ ≤ weightW d * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
        mul_le_mul_of_nonneg_right hG_le (Finset.sum_nonneg fun _ _ => by positivity)

lemma selbergS_lower {d R : ℕ} (hd : 2 ∣ d) (hd_pos : 0 < d) (hR : 1 ≤ R) :
    (Real.log (Nat.sqrt R) / weightW d) ^ 2 ≤ selbergS d R := by
  let M := Nat.sqrt R
  have hM1 : 1 ≤ M := Nat.le_sqrt.mpr (by simpa using hR)
  have hMM_R : M * M ≤ R := Nat.sqrt_le R
  let A := (Finset.Icc 1 M).filter (fun a => a.Coprime d)
  have hw_pos : 0 < weightW d := by
    unfold weightW
    refine Finset.prod_pos fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_pos (by linarith) (by linarith)
  have hlog_le : Real.log M / weightW d ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    rw [div_le_iff₀ hw_pos, mul_comm]
    exact (log_le_harmonic M hM1).trans (harmonic_coprime_lower hd_pos)
  have hlog_nn : 0 ≤ Real.log M / weightW d := by
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hw_pos.le
  have hsq_le : (Real.log M / weightW d) ^ 2 ≤
      ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    calc (Real.log M / weightW d) ^ 2 ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_congr rfl fun ab _ => by ring
  let rad : ℕ × ℕ → ℕ := fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p
  let Kset := (sqfreeUpTo R).filter (fun k => k.Coprime d)
  have hmap : ∀ ab ∈ A ×ˢ A, rad ab ∈ Kset := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have ha_cop := (Finset.mem_filter.mp ha).2
    have hb_cop := (Finset.mem_filter.mp hb).2
    have hprod_pos : 0 < a * b := Nat.mul_pos ha_icc.1 hb_icc.1
    have hrad_pos : 0 < rad (a, b) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hrad_dvd : rad (a, b) ∣ a * b := Nat.prod_primeFactors_dvd (a * b)
    have hrad_le : rad (a, b) ≤ R := by
      calc rad (a, b) ≤ a * b := Nat.le_of_dvd hprod_pos hrad_dvd
        _ ≤ M * M := Nat.mul_le_mul ha_icc.2 hb_icc.2
        _ ≤ R := hMM_R
    have hrad_sq : Squarefree (rad (a, b)) :=
      squarefree_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
    have hrad_cop : (rad (a, b)).Coprime d := (ha_cop.mul_left hb_cop).coprime_dvd_left hrad_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩,
      hrad_sq⟩, hrad_cop⟩
  have hfiber :
      ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
        ∑ k ∈ Kset, ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = k),
          (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    exact (Finset.sum_fiberwise_of_maps_to hmap _).symm
  have hle_K : ∑ k ∈ Kset, ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = k),
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤ ∑ k ∈ Kset, (hD d k)⁻¹ := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk_sqf, hk_cop⟩ := Finset.mem_filter.mp hk
    exact rad_fiber_sum_le hd (Finset.mem_filter.mp hk_sqf).2 hk_cop
  have hle_S : ∑ k ∈ Kset, (hD d k)⁻¹ ≤ selbergS d R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => inv_nonneg.mpr (hD_pos hd).le)
  exact hsq_le.trans (hfiber ▸ hle_K.trans hle_S)
end TwinUpper
end

section
namespace TwinBilinear
open Filter Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_nat : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end
end TwinBilinear
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def cap (t : ℝ) := ⌊Real.exp t⌋₊

lemma below_cap {t : ℝ} {d : ℕ} (hd : 0 < d) :
    d ≤ cap t ↔ Real.log d ≤ t := by
  rw [cap,Nat.le_floor_iff (Real.exp_pos _).le,Real.log_le_iff_le_exp (by positivity)]

lemma cap_pos {t : ℝ} (ht : 0 ≤ t) : 1 ≤ cap t :=
  (below_cap one_pos).mpr (by simpa)
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

lemma cap_log {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.log (cap t) ∧ t - Real.log (cap t) ≤ 1 := by
  have hu := cap_pos ht
  have hh : (1:ℝ) ≤ cap t := by exact_mod_cast hu
  have hp : 0 < (cap t:ℝ) := by linarith
  have hs : Real.exp t ≤ 2*(cap t:ℝ) := by
    have h : Real.exp t < (cap t:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have he := Real.log_le_log (Real.exp_pos _) hs
  rw [Real.log_exp,Real.log_mul (by norm_num) hp.ne'] at he
  exact ⟨sub_nonneg.mpr ((below_cap hu).mp le_rfl),by linarith [Real.log_two_lt_d9]⟩
end
end TwinSelberg
end

section
namespace TwinCenter
open Finset TwinUpper
noncomputable section

def poly (d w : ℕ) := if d*w = 1 then 1 else w*(d*w-2)

lemma poly_mod {d : ℕ} (hd : 1 ≤ d) (q w : ℕ) :
    q ∣ poly d w ↔ (w:ZMod q) * ((d:ZMod q)*w-2) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  rcases w with _|w
  · simp [poly]
  by_cases he : d*w.succ = 1
  · have hd1 : d = 1 := Nat.eq_one_of_dvd_one (he ▸ dvd_mul_right d w.succ)
    subst d
    have hw : w = 0 := by simpa using he
    subst w
    simp [poly,show (1:ZMod q) - 2 = -1 by ring]
  have hh : 1 ≤ d*w.succ := le_trans hd (Nat.le_mul_of_pos_right d (Nat.succ_pos w))
  have hl : 2 ≤ d*w.succ := by omega
  simp only [poly,if_neg he,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_ofNat]

lemma poly_congr {d q x y : ℕ} (hd : 1 ≤ d) (h : x ≡ y [MOD q]) :
    q ∣ poly d x ↔ q ∣ poly d y := by
  rw [poly_mod hd,poly_mod hd,(ZMod.natCast_eq_natCast_iff x y q).mpr h]

def roots (d q : ℕ) := ((Finset.range q).filter (fun x => q ∣ poly d x)).card

lemma roots_zmod {d : ℕ} (hd : 1 ≤ d) (q : ℕ) [NeZero q] :
    roots d q = (Finset.univ.filter
      (fun x : ZMod q => x * ((d:ZMod q)*x-2) = 0)).card := by
  refine Finset.card_bij (fun x _ => (x : ZMod q)) (fun x hx => ?_)
    (fun x₁ hx₁ x₂ hx₂ heq => ?_) fun x hx => ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
  · exact mem_filter.mpr ⟨mem_univ _,(poly_mod hd q x).mp (mem_filter.mp hx).2⟩
  · have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx₁).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx₂).1)] at hv
  · refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), (poly_mod hd q x.val).mpr ?_⟩
    simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp hx).2

lemma roots_prime {d p : ℕ} (hd : 1 ≤ d) (ho : Odd d) (hp : p.Prime) :
    roots d p = omegaD (2*d) p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [roots_zmod hd, omegaD]
  by_cases h : p ∣ d
  · have he : (d:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hne : (2:ZMod p) ≠ 0 := by
      intro h2
      have h2' := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
      exact ho.not_two_dvd_nat (heq ▸ h)
    rw [if_pos (dvd_mul_of_dvd_right h _),show univ.filter
        (fun x : ZMod p => x*((d:ZMod p)*x-2)=0) = {0} by
          ext x; simp [he,hne]]
    simp
  have he : (d:ZMod p) ≠ 0 := fun hu => h ((ZMod.natCast_eq_zero_iff _ _).mp hu)
  rw [show univ.filter (fun x : ZMod p => x*((d:ZMod p)*x-2)=0) =
        {0,2/(d:ZMod p)} by
          ext x; simp [sub_eq_zero, mul_comm (d:ZMod p), ← eq_div_iff he]]
  by_cases h2 : p ∣ 2
  · have he' : (2:ZMod p) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff 2 p).mpr h2
    rw [if_pos (dvd_mul_of_dvd_left h2 _)]
    simp [he']
  rw [if_neg (fun hv => (hp.dvd_mul.mp hv).elim h2 h),card_pair]
  have he' : (2:ZMod p) ≠ 0 := fun hu => h2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hu))
  exact (div_ne_zero he' he).symm

lemma roots_mul_coprime {d a b : ℕ} (hd : 1 ≤ d) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    roots d (a * b) = roots d a * roots d b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha.ne' hb.ne'⟩
  rw [roots_zmod hd, roots_zmod hd, roots_zmod hd, ← Finset.card_product]
  let e := ZMod.chineseRemainder hab
  have he : e 2 = (2,2) := by
    rw [show (2:ZMod (a*b)) = 1+1 from by norm_num, map_add, map_one]
    ext <;> norm_num
  refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun x₁ _ x₂ _ h => e.injective h) ?_
  · simpa [Prod.ext_iff,he] using congrArg e (Finset.mem_filter.1 hx).2
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at huv
    refine ⟨e.symm (u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, e.injective ?_⟩,
      e.apply_symm_apply _⟩
    simpa [Prod.ext_iff,he] using huv

lemma linear_classes {d q : ℕ} (hd : 1 ≤ d) (ho : Odd d) (hq : Squarefree q) :
    ((Finset.range q).filter (fun x => q ∣ poly d x)).card = gD (2*d) q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases eq_or_ne q 1 with rfl | hq1
    · simp [gD_one,poly]
    obtain ⟨p, hp, q', rfl⟩ := Nat.exists_prime_and_dvd hq1
    have hq' := hq.of_mul_right
    have hc := Nat.coprime_of_squarefree_mul hq
    have h0 := Nat.pos_of_ne_zero hq'.ne_zero
    exact (roots_mul_coprime hd hp.pos h0 hc).trans (by
      rw [roots_prime hd ho hp, roots, ih q' (lt_mul_left h0 hp.one_lt) hq',
        gD_mul_coprime hp.ne_zero h0.ne' hc, gD_prime hp])
end
end TwinCenter
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinUpper

lemma weight_pos (a : ℕ) : 0 < weightW a := by
  refine prod_pos fun p hp => ?_
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_pos (by linarith) (by linarith)

lemma weight_one (a : ℕ) : 1 ≤ weightW a := by
  refine one_le_prod (fun p hp => ?_)
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact (one_le_div (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open ShiftedPrimeBrun

def primeRecip (X : ℕ) := ∑ q ∈ X.primesLE, (1:ℝ)/q

lemma recip_step {X : ℕ} (hx : 2 ≤ X) :
    primeRecip (X+1) ≤ primeRecip X +
      (mangoldtSum (X+1) - mangoldtSum X)/Real.log (X+1:ℕ) := by
  have hm : mangoldtSum (X+1) - mangoldtSum X = (Λ (X+1):ℝ)/(X+1:ℕ) := by
    rw [mangoldtSum,mangoldtSum,sum_Ioc_succ_top (by omega),add_sub_cancel_left]
  rw [hm]
  have hl : 0 < Real.log (X+1:ℕ) := Real.log_pos (by exact_mod_cast (show 1<X+1 by omega))
  unfold primeRecip
  by_cases hp : Nat.Prime (X+1)
  · have hh : (X+1).primesLE = insert (X+1) X.primesLE := by
      ext q
      simp only [Nat.mem_primesLE,mem_insert]
      rcases eq_or_ne q (X+1) with rfl|hn
      · simp [hp]
      · constructor
        · rintro ⟨hu,ht⟩; exact Or.inr ⟨by omega,ht⟩
        · rintro (h | ⟨h,h'⟩)
          · contradiction
          · exact ⟨by omega,h'⟩
    rw [hh,sum_insert (by simp [Nat.mem_primesLE]),vonMangoldt_apply_prime hp,add_comm]
    refine le_of_eq ?_
    congr 1
    field_simp
  have hh : (X+1).primesLE = X.primesLE := by
    ext q
    simp only [Nat.mem_primesLE]
    have hu : Nat.Prime q → q ≠ X+1 := by rintro h rfl; contradiction
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨by have := hu h';omega,h'⟩
  rw [hh]
  exact le_add_of_nonneg_right (div_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) hl.le)

lemma slope {a b e : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ e) :
    (b-a+e)/b - e/a ≤ Real.log b - Real.log a := by
  have hb := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h1 := div_le_div_of_nonneg_left he ha hab
  have h2 : (b-a+e)/b = 1-a/b+e/b := by field_simp
  linarith

def balance (X : ℕ) := primeRecip X +
  (Real.log X+7-mangoldtSum X)/Real.log X - Real.log (Real.log X)

lemma balance_mono {X : ℕ} (hx : 2 ≤ X) : balance (X+1) ≤ balance X := by
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have ht : Real.log X ≤ Real.log (X+1:ℕ) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_succ X)
  have hs := slope hl ht (sub_nonneg.mpr (mangoldtSum_bounds (by omega : 0<X)).2)
  have hh : (Real.log (X+1:ℕ)-Real.log X+(Real.log X + 7 - mangoldtSum X)) /
      Real.log (X+1:ℕ) = (mangoldtSum (X+1)-mangoldtSum X) / Real.log (X+1:ℕ) +
      (Real.log (X+1:ℕ)+7-mangoldtSum (X+1))/Real.log (X+1:ℕ) := by ring
  rw [hh] at hs
  unfold balance
  linarith only [hs,recip_step hx]

theorem reciprocal_bound {X : ℕ} (hx : 2 ≤ X) :
    primeRecip X ≤ Real.log (Real.log X) + balance 2 := by
  have h : balance X ≤ balance 2 := by
    induction X, hx using Nat.le_induction with
    | base => exact le_rfl
    | succ X h ih => exact (balance_mono h).trans ih
  have hl : 0 ≤ (Real.log X+7-mangoldtSum X)/Real.log X :=
    div_nonneg (sub_nonneg.mpr (mangoldtSum_bounds (by omega : 0<X)).2) (Real.log_natCast_nonneg X)
  rw [balance] at h
  linarith only [hl,h]
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma sf_dvd {a b : ℕ} (hs : Squarefree a) (hb : b ≠ 0) :
    a ∣ b ↔ a.primeFactors ⊆ b.primeFactors := by
  convert Nat.prod_primeFactors_dvd_iff (n:=a) hb using 2
  exact (Nat.prod_primeFactors_of_squarefree hs).symm

lemma sf_card {a : ℕ} (hs : Squarefree a) : a.divisors.card = 2^a.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  refine (prod_congr rfl (g:=fun _ : ℕ => 2) (fun p hp => ?_)).trans (prod_const _)
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.1]
end
end TwinCenter
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg TwinBilinear
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

lemma recip_delta {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
    primeRecip y - primeRecip x ≤
      Real.log (Real.log y) - Real.log (Real.log x) + 8/Real.log x := by
  have hb : balance y ≤ balance x := by
    induction y,hy using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (balance_mono (hx.trans hn)).trans ih
  have ht := div_nonneg (sub_nonneg.mpr (mangoldtSum_bounds (by omega : 0<y)).2)
    (Real.log_natCast_nonneg y)
  have hl := (mangoldtSum_bounds (by omega : 0<x)).1
  have h1 := div_le_div_of_nonneg_right
    (show Real.log x+7-mangoldtSum x ≤ 8 by linarith only [hl])
    (Real.log_natCast_nonneg x)
  unfold balance at hb
  linarith only [hb,ht,h1]
end
end TwinLinear
end

section
namespace TwinProduct
open Filter Finset ArithmeticFunction TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def both (i j p : ℕ) (h : ℕ → ℝ) :=
  if p ∈ i.primeFactors ∨ p ∈ j.primeFactors then h p else 1

def gramSum (P I : Finset ℕ) (h f : ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, f i * f j * ∏ p ∈ P, both i j p h

def avoid (p : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  if p ∈ i.primeFactors then 0 else f i

def unhit (P I : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ I, if ∀ p ∈ P, p ∉ i.primeFactors then f i else 0

lemma gram_step {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (I : Finset ℕ) (h f : ℕ → ℝ) :
    gramSum (insert p P) I h f =
      h p * gramSum P I h f + (1-h p) * gramSum P I h (avoid p f) := by
  unfold gramSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_insert hp]
  by_cases hi : p ∈ i.primeFactors <;> by_cases hj : p ∈ j.primeFactors <;>
    simp [both,avoid,hi,hj] <;> ring

lemma unhit_step (p : ℕ) (P I : Finset ℕ) (f : ℕ → ℝ) :
    unhit (insert p P) I f = unhit P I (avoid p f) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [avoid,forall_mem_insert]
  split_ifs <;> first | rfl | tauto

theorem gram_lower (P I : Finset ℕ) (h f : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p ∧ h p ≤ 1) :
    (∏ p ∈ P, (1-h p)) * unhit P I f ^ 2 ≤ gramSum P I h f := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [gramSum,unhit,sq,sum_mul_sum]
  | @insert p P hp ih =>
    obtain ⟨h1,h2⟩ := hh p (mem_insert_self ..)
    have hs := fun q hq => hh q (mem_insert_of_mem hq)
    have h0 : 0 ≤ gramSum P I h f :=
      le_trans (mul_nonneg (prod_nonneg fun q hq => sub_nonneg.mpr (hs q hq).2)
        (sq_nonneg _)) (ih f hs)
    rw [gram_step hp,prod_insert hp,mul_assoc,unhit_step]
    exact le_add_of_nonneg_of_le (mul_nonneg h1 h0)
      (mul_le_mul_of_nonneg_left (ih _ hs) (sub_nonneg.mpr h2))
end
end TwinProduct
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma divisor_product {b a : ℕ} (hc : b.Coprime a) (f : ℕ → ℝ) :
    (∑ d ∈ (b*a).divisors, f d) =
      ∑ v ∈ b.divisors, ∑ u ∈ a.divisors, f (v*u) := by
  rw [hc.divisors_mul,sum_map]
  change (∑ z ∈ (b.divisors ×ˢ a.divisors).attach, f (z.val.1 * z.val.2)) = _
  rw [sum_attach _ (fun z : ℕ × ℕ => f (z.1*z.2)),sum_product]
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def floorExp (t : ℝ) := ⌊Real.exp t⌋₊

lemma floorExp_bounds {t : ℝ} (ht : 2 ≤ t) :
    2 ≤ floorExp t ∧ t/2 ≤ Real.log (floorExp t) ∧ Real.log (floorExp t) ≤ t := by
  have hh : 2 ≤ floorExp t := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by
    push_cast;linarith [Real.add_one_le_exp t])
  have h2 : (2:ℝ) ≤ floorExp t := by exact_mod_cast hh
  have h0 : (0:ℝ) < floorExp t := by linarith
  have h1 : Real.exp t ≤ 2 * (floorExp t:ℝ) := by
    have h : Real.exp t < (floorExp t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨hh,?_,(Real.log_le_iff_le_exp h0).mpr (Nat.floor_le (Real.exp_pos _).le)⟩
  have hl := Real.log_le_log (Real.exp_pos t) h1
  rw [Real.log_exp,Real.log_mul (by norm_num) h0.ne'] at hl
  linarith [Real.log_two_lt_d9]
end
end TwinCenter
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_3x {x : ℕ} (hx : 0 < x) :
    Real.log (3*x:ℕ) ≤ Real.log x + 2 := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

lemma abs_mu_le (d : ℕ) : |(μ d:ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=d))
end
end TwinCenter
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def cut (m : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d:ℝ) * max (t-Real.log d) 0
end
end TwinCenter
end

section
namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

lemma gram_nn (P I : Finset ℕ) (h f : ℕ → ℝ)
    (hh : ∀ p ∈ P, 0 ≤ h p ∧ h p ≤ 1) : 0 ≤ gramSum P I h f :=
  le_trans (mul_nonneg (prod_nonneg fun p hp => sub_nonneg.mpr (hh p hp).2)
    (sq_nonneg _)) (gram_lower P I h f hh)

lemma avoid_gram (hp : p ∈ P) (I : Finset ℕ) (h f : ℕ → ℝ)
    (hh : ∀ p ∈ P, 0 ≤ h p ∧ h p ≤ 1) :
    (1-h p) * gramSum P I h (avoid p f) ≤ gramSum P I h f := by
  have e : avoid p (avoid p f) = avoid p f := by
    funext i
    unfold avoid
    split <;> rfl
  have hn := gram_nn (P.erase p) I h f (fun _ hq => hh _ (mem_erase.mp hq).2)
  have h0 := mul_nonneg (hh p hp).1 hn
  have he := notMem_erase p P
  have u := gram_step he I h f
  have v := gram_step he I h (avoid p f)
  rw [insert_erase hp] at u
  rw [insert_erase hp,e] at v
  rw [u,v]
  linarith

def omitOn (A : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if Disjoint A i.primeFactors then f i else 0

lemma omit_insert (p : ℕ) (A : Finset ℕ) (f : ℕ → ℝ) :
    omitOn (insert p A) f = avoid p (omitOn A f) := by
  funext i
  simp only [omitOn,avoid,disjoint_insert_left]
  split_ifs <;> first | rfl | tauto
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

theorem omit_gram (ha : A ⊆ P) (I : Finset ℕ) (h f : ℕ → ℝ)
    (hh : ∀ p ∈ P, 0 ≤ h p ∧ h p ≤ 1) :
    (∏ p ∈ A, (1-h p)) * gramSum P I h (omitOn A f) ≤ gramSum P I h f := by
  induction A using Finset.induction_on with
  | empty =>
    have e : omitOn ∅ f = f := by ext i; simp [omitOn]
    rw [e, prod_empty,one_mul]
  | @insert p A hp ih =>
    have hpa : p ∈ P := ha (mem_insert_self ..)
    have ha' : A ⊆ P := fun i hi => ha (mem_insert_of_mem hi)
    rw [prod_insert hp, omit_insert, mul_comm (1-h p),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (avoid_gram hpa I h (omitOn A f) hh)
      (prod_nonneg fun _ hi => sub_nonneg.mpr (hh _ (ha' hi)).2)).trans (ih ha')

def density (D p : ℕ) : ℝ := omegaD (2*D) p / (p:ℝ)

lemma density_range (D : ℕ) (hp : Nat.Prime p) :
    0 ≤ density D p ∧ density D p ≤ 1 := by
  have he : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (0:ℝ) < p := by linarith
  have hp2 := hp.two_le
  unfold density omegaD
  split <;> constructor <;> first | positivity | rw [div_le_iff₀ h]; norm_num; omega

lemma density_prod (D : ℕ) :
    ∏ p ∈ D.primeFactors, (1-density D p) = (weightW D)⁻¹ := by
  rw [weightW,← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hv := Nat.dvd_of_mem_primeFactors hp
  rw [density,omegaD,if_pos (dvd_mul_of_dvd_right hv 2),Nat.cast_one,inv_div,sub_div]
  have h : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [div_self h.ne']
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def primes (D R : ℕ) := D.primeFactors ∪ R.primesLE

lemma primes_prime (hp : p ∈ primes D R) : p.Prime := by
  rcases mem_union.mp hp with h|h
  · exact Nat.prime_of_mem_primeFactors h
  · exact (Nat.mem_primesLE.mp h).2

lemma primes_contain (D : ℕ) (hr : r ∈ sqfreeUpTo R) : r.primeFactors ⊆ primes D R := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hr).1
  intro p hp
  exact mem_union_right _ (Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd h1 (Nat.dvd_of_mem_primeFactors hp)).trans h2,Nat.prime_of_mem_primeFactors hp⟩)

lemma density_eq (D : ℕ) (hr : r ∈ sqfreeUpTo R) (hn : n ∈ sqfreeUpTo R) :
    rhoD (2*D) (r.lcm n) = ∏ p ∈ primes D R, both r n p (density D) := by
  have hs := (mem_filter.mp hr).2
  have ht := (mem_filter.mp hn).2
  have hu := squarefree_lcm hs ht
  have h : rhoD (2*D) (r.lcm n) = ∏ p ∈ (r.lcm n).primeFactors, density D p := by
    rw [rhoD,gD,Nat.cast_prod]
    unfold density
    rw [prod_div_distrib,← Nat.cast_prod (s := (r.lcm n).primeFactors) (f := fun p => p),Nat.prod_primeFactors_of_squarefree hu]
  rw [h,primeFactors_lcm_eq hs.ne_zero ht.ne_zero]
  refine prod_subset_one_on_sdiff (union_subset (primes_contain D hr) (primes_contain D hn)) ?_ ?_
  · intro p hp
    exact if_neg (by simpa only [←mem_union] using (mem_sdiff.mp hp).2)
  intro p hp
  exact (if_pos (mem_union.mp hp)).symm

lemma gram_eq (D R : ℕ) (f : ℕ → ℝ) :
    gramSum (primes D R) (sqfreeUpTo R) (density D) f =
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R, f r₁ * f r₂ * rhoD (2*D) (Nat.lcm r₁ r₂) := by
  refine sum_congr rfl fun r₁ h₁ => sum_congr rfl fun r₂ h₂ => ?_
  rw [density_eq D h₁ h₂]
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def coeff (D R : ℕ) := omitOn D.primeFactors (selbergLambda (2*D) R)

theorem coeff_bound (D : ℕ) (hR : 1 ≤ R) :
    (∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
      coeff D R r₁ * coeff D R r₂ * rhoD (2*D) (Nat.lcm r₁ r₂)) ≤
      weightW D * (selbergS (2*D) R)⁻¹ := by
  have hi := omit_gram (A:=D.primeFactors) (P:=primes D R) subset_union_left (sqfreeUpTo R)
    (density D) (selbergLambda (2*D) R) (fun _ hp => density_range D (primes_prime hp))
  rw [density_prod,gram_eq,gram_eq,selberg_quad_eq (dvd_mul_right _ _) hR] at hi
  exact (inv_mul_le_iff₀ (weight_pos D)).mp hi

lemma coeff_le (D : ℕ) (hR : 1 ≤ R) (hr : r ∈ sqfreeUpTo R) : |coeff D R r| ≤ 1 := by
  unfold coeff omitOn
  split
  · exact abs_selbergLambda_le_one (dvd_mul_right _ _) hR hr
  simp
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

lemma coeff_one (D : ℕ) (hR : 1 ≤ R)
    (hm : ∀ q : ℕ, q.Prime → q ≤ R → q ∣ poly D m → q ∣ D)
    (hD : 0 < D) :
    ∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r = 1 := by
  have h1 : 1 ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m) :=
    mem_filter.mpr ⟨one_mem_sqfreeUpTo hR,one_dvd _⟩
  rw [sum_eq_single_of_mem 1 h1]
  · simpa [coeff,omitOn] using selbergLambda_one (d:=2*D) (dvd_mul_right _ _) hR
  intro r hr hn
  obtain ⟨hr,hd⟩ := mem_filter.mp hr
  obtain ⟨hv,hs⟩ := mem_filter.mp hr
  obtain ⟨hl,hu⟩ := mem_Icc.mp hv
  obtain ⟨q,hq,hqr⟩ := Nat.exists_prime_and_dvd hn
  have hqD := hm q hq ((Nat.le_of_dvd hl hqr).trans hu) (hqr.trans hd)
  have hc : ¬Disjoint D.primeFactors r.primeFactors :=
    fun h => (disjoint_left.mp h (Nat.mem_primeFactors.mpr ⟨hq,hqD,hD.ne'⟩))
      (Nat.mem_primeFactors.mpr ⟨hq,hqr,hs.ne_zero⟩)
  exact if_neg hc
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}
variable {t : ℝ}

lemma double_weight (hd : 0 < D) (ho : Odd D) : weightW (2*D) = 2*weightW D := by
  have hc : Nat.Coprime 2 D := Nat.coprime_two_left.mpr ho
  rw [weightW,Nat.primeFactors_mul (by decide) hd.ne',
    prod_union ((Nat.disjoint_primeFactors (by decide) hd.ne').mpr hc),weightW]
  norm_num [Nat.prime_two.primeFactors]

def level (t : ℝ) := (floorExp (t/4))^2

lemma level_spec (ht : 16 ≤ t) :
    1 ≤ level t ∧ t/8 ≤ Real.log (Nat.sqrt (level t)) ∧ Real.log (level t) ≤ t/2 := by
  obtain ⟨ha,hb,hc⟩ := floorExp_bounds (show 2 ≤ t/4 by linarith)
  have hu : 0 < floorExp (t/4) := by omega
  rw [level,show Nat.sqrt ((floorExp (t/4))^2) = floorExp (t/4) by rw [sq,Nat.sqrt_eq],
    Nat.cast_pow,Real.log_pow]
  push_cast
  exact ⟨one_le_pow₀ (by omega),by linarith,by linarith⟩

theorem level_control (hd : 0 < D) (ho : Odd D) (ht : 16 ≤ t) :
    weightW D * (selbergS (2*D) (level t))⁻¹ ≤
      256 * (weightW D)^3 / t^2 := by
  obtain ⟨hz,hz',_⟩ := level_spec ht
  have hw := weight_pos D
  have hp : 0 < t := by linarith
  have hh := selbergS_lower (d:=2*D) (dvd_mul_right _ _) (by positivity) hz
  rw [double_weight hd ho] at hh
  have h1 := (pow_le_pow_left₀ (by positivity : 0 ≤ t/8/(2*weightW D))
    (div_le_div_of_nonneg_right hz' (by positivity)) 2).trans hh
  rw [← one_div]
  refine le_trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by positivity : 0 < (t/8/(2*weightW D))^2) h1) hw.le) ?_
  field_simp
  norm_num
end
end TwinNair
end

section
namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def size (A : Finset ℕ) : ℝ := ∑ q ∈ A, Real.log q

def value (A : Finset ℕ) : ℕ := ∏ q ∈ A, q

def initial (m : ℕ) (t : ℝ) := m.primeFactors.filter fun q : ℕ => Real.log q ≤ t

def scale (x j : ℕ) := Real.log x / (j:ℝ)

lemma value_pos (ha : ∀ q ∈ A, Nat.Prime q) : 0 < value A :=
  prod_pos fun q hq => (ha q hq).pos

lemma log_value (ha : ∀ q ∈ A, Nat.Prime q) : Real.log (value A) = size A := by
  rw [value, Nat.cast_prod,Real.log_prod fun q hq => Nat.cast_ne_zero.mpr (ha q hq).ne_zero]
  rfl

lemma value_dvd (ha : A ⊆ m.primeFactors) : value A ∣ m :=
  (prod_dvd_prod_of_subset A m.primeFactors (fun q => q) ha).trans (Nat.prod_primeFactors_dvd m)

lemma size_le (hm : 0 < m) (ha : A ⊆ m.primeFactors) : size A ≤ Real.log m := by
  have h : ∀ q ∈ A, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors (ha hq)
  rw [← log_value h]
  exact Real.log_le_log (Nat.cast_pos.mpr (value_pos h))
    (Nat.cast_le.mpr (Nat.le_of_dvd hm (value_dvd ha)))

lemma select_between {B : Finset ℕ} {u : ℝ} (ha : A ⊆ B) (hl : size A ≤ 2*u)
    (hu : 2*u ≤ size B) (hw : ∀ q ∈ B, Real.log q ≤ u) :
    ∃ T : Finset ℕ, A ⊆ T ∧ T ⊆ B ∧ u ≤ size T ∧ size T ≤ 2*u := by
  by_cases h : u ≤ size A
  · exact ⟨A,Subset.rfl,ha,h,hl⟩
  have h0 : 0 ≤ size A := sum_nonneg (fun q _ => Real.log_natCast_nonneg q)
  let S := B.powerset.filter fun T => A ⊆ T ∧ u ≤ size T
  have hB : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ha,by linarith⟩
  obtain ⟨T,hT,hi⟩ := exists_min_image S card ⟨B,hB⟩
  obtain ⟨ht,ha,hsize⟩ := mem_filter.mp hT
  have ht' := mem_powerset.mp ht
  refine ⟨T,ha,ht',hsize,?_⟩
  have hn : ¬T ⊆ A := fun he => h (by rwa [← Subset.antisymm he ha])
  obtain ⟨q,hq,hq'⟩ := not_subset.mp hn
  have hc : size (T.erase q) < u := by
    by_contra! he
    have hall : A ⊆ T.erase q := fun a h => mem_erase.mpr
      ⟨fun eq => hq' (eq ▸ h),ha h⟩
    exact (card_erase_lt_of_mem hq).not_ge (hi _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset q T).trans ht'),hall,he⟩))
  unfold size at hc ⊢
  rw [← sum_erase_add T _ hq]
  linarith [hw q (ht' hq)]
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}
variable {J : ℕ}

def admissible (x J : ℕ) := 16 ≤ J ∧ scale x J < Real.log 2

lemma scale_pos (hx : 2 ≤ x) (hj : 0 < j) : 0 < scale x j := by
  exact div_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega))) (Nat.cast_pos.mpr hj)

lemma initial_anti (m : ℕ) {s t : ℝ} (h : t ≤ s) : initial m t ⊆ initial m s :=
  fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.trans h⟩

lemma last_empty (hJ : admissible x J) (m : ℕ) : initial m (scale x J) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  have hp := Nat.prime_of_mem_primeFactors h1
  have h3 : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
  exact ((Real.log_le_log (by norm_num) h3).trans h2).not_gt hJ.2
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

lemma previous_scale (x : ℕ) (hj : 16 < j) :
    scale x j ≤ scale x (j-1) ∧ scale x (j-1) ≤ 2 * scale x j := by
  have h : (16:ℝ) < j := by exact_mod_cast hj
  have ht : (0:ℝ) < (j:ℝ)-1 := by linarith
  have hv : (0:ℝ) < j := by linarith
  rw [scale,scale, Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  refine ⟨div_le_div_of_nonneg_left (Real.log_natCast_nonneg x) ht (by linarith),?_⟩
  field_simp
  nlinarith [Real.log_natCast_nonneg x]
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def eligible (x j : ℕ) := x.primesLE.filter fun q : ℕ => Real.log q ≤ 2*scale x j
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def bounded (w : ℕ → ℝ) : Prop := ∀ q : ℕ, q.Prime → 0 ≤ w q ∧ w q ≤ 4

def W (w : ℕ → ℝ) (m : ℕ) := ∏ q ∈ m.primeFactors, w q

lemma eligible_prime (hq : q ∈ eligible x j) : q.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
variable {w : ℕ → ℝ}

lemma W_nn (hw : bounded w) (m : ℕ) : 0 ≤ W w m :=
  prod_nonneg fun _ hq => (hw _ (Nat.prime_of_mem_primeFactors hq)).1
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

lemma size_nonneg (A : Finset ℕ) : 0 ≤ size A :=
  sum_nonneg fun q _ => Real.log_natCast_nonneg q
end
end TwinNair
end

section
namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

lemma cubic {u : ℝ} (hu : 2 ≤ u) : (u/(u-1))^3 ≤ 8 ∧ (u/(u-1))^3 ≤ 1 + 14/u := by
  have hd : 0 < u-1 := by linarith
  have hp : 0 < u := by linarith
  have h : u/(u-1) ≤ 2 := by rw [div_le_iff₀ hd];linarith
  have h0 := div_pos hp hd
  constructor
  · exact (pow_le_pow_left₀ h0.le h 3).trans (by norm_num)
  have h' : u/(u-1)-1 ≤ 2/u := by field_simp;linarith
  have hs : 0 ≤ u/(u-1)-1 := by rw [sub_nonneg,le_div_iff₀ hd];linarith
  have he : (u/(u-1))^2+u/(u-1)+1 ≤ 7 := by nlinarith
  have hw : (u/(u-1)-1) * ((u/(u-1))^2+u/(u-1)+1) ≤ 14/u :=
    (mul_le_mul_of_nonneg_left he hs).trans ((mul_le_mul_of_nonneg_right h' (by norm_num :
      (0:ℝ) ≤ 7)).trans_eq (by ring))
  linarith only [hw]
variable {w : ℕ → ℝ} {t : ℝ}
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def harmonic (w : ℕ → ℝ) (x : ℕ) := ∑ q ∈ x.primesLE, w q / q
variable {w : ℕ → ℝ}
end
end TwinNair
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap cap_log cap_pos below_cap)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

def odds (x : ℕ) := (Ioc x (2*x)).filter Odd
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap cap_log cap_pos below_cap)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

lemma shift_odd (hn : Odd n) : Odd (n+2) := hn.add_even (by decide)
end
end TwinDual
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap cap_log cap_pos below_cap)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinCenter (log_3x)
variable {y q : ℕ}

def composites (x : ℕ) :=
  (odds x).filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
end
end TwinDual
end

section
namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}
open MeasureTheory (volume)

lemma ramp_cont (u : ℝ) : Continuous (fun t : ℝ => max (t-u) 0) :=
  (continuous_id.sub continuous_const).max continuous_const
end
end TwinQuadratic
end

section
namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinNair (W value value_pos)
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def M (m : ℕ) (f : ℝ → ℝ) (t : ℝ) := ∑ d ∈ m.divisors, (μ d:ℝ)* f (t-Real.log d)

lemma M_step (f : ℝ → ℝ) {q r : ℕ} (hp : q.Prime) (hc : q.Coprime r) (t : ℝ) :
    M (q*r) f t = M r f t - M r f (t - Real.log q) := by
  rw [M,TwinCenter.divisor_product hc,hp.divisors,sum_pair hp.ne_one.symm,M,M,sub_eq_add_neg,
    ← sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · simp
  refine sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hq := hp.pos
  rw [isMultiplicative_moebius.map_mul_of_coprime
    (hc.of_dvd_right (Nat.mem_divisors.mp hd).1),moebius_apply_prime hp, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),← sub_sub]
  push_cast
  ring

def Primes (A : Finset ℕ) : Prop := ∀ q ∈ A, Nat.Prime q

lemma Primes.tail (h : Primes (insert p A)) : Primes A :=
  fun q hq => h q (mem_insert_of_mem hq)

lemma Primes.first (h : Primes (insert p A)) : Nat.Prime p :=
  h _ (mem_insert_self ..)

lemma M_insert (h : Primes (insert p A)) (hp : p ∉ A) (f : ℝ → ℝ) (t : ℝ) :
    M (value (insert p A)) f t = M (value A) f t - M (value A) f (t-Real.log p) := by
  have he : value (insert p A) = p * value A := prod_insert hp
  have hs := TwinUpper.squarefree_prod_primes h
  change Squarefree (value (insert p A)) at hs
  rw [he] at hs
  rw [he,M_step f h.first (Nat.coprime_of_squarefree_mul hs)]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinNair (W value value_pos)
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

lemma prime_set (m : ℕ) : Primes m.primeFactors :=
  fun _ hq => Nat.prime_of_mem_primeFactors hq

theorem M_rad (hm : 0 < m) (f : ℝ → ℝ) (t : ℝ) :
    M m f t = M (value m.primeFactors) f t := by
  have hv := value_pos (prime_set m)
  refine (sum_subset ?_ ?_).symm
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans
      (Nat.prod_primeFactors_dvd m),hm.ne'⟩
  intro d hd hn
  have hz : μ d = 0 := by
    by_contra he
    have hs := moebius_ne_zero_iff_squarefree.mp he
    apply hn
    refine Nat.mem_divisors.mpr ⟨(TwinCenter.sf_dvd hs hv.ne').mpr ?_,hv.ne'⟩
    rw [value,Nat.primeFactors_prod_primeFactors]
    exact (TwinCenter.sf_dvd hs hm.ne').mp (Nat.mem_divisors.mp hd).1
  simp [hz]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinNair (W value value_pos)
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def tone (s a : ℝ) (t : ℝ) := Real.cos (2*s*t+a)
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinNair (W value value_pos)
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def freq (k : ℕ) := Real.pi * (k:ℝ)
end
end TwinSmooth
end

section
namespace TwinInverse
open Finset Filter
open scoped Topology Classical ComplexConjugate
noncomputable section
variable {p q r d m n a b c u v x y z N K : ℕ} {δ ε : ℝ}
open TwinCenter TwinUpper
variable {D Y Z H A R : ℕ}

lemma interval_class (hr : 0 < r) (x N v : ℕ) :
    |(((Ioc x (x+N)).filter fun n => n ≡ v [MOD r]).card:ℝ) - (N:ℝ)/r| ≤ 1 := by
  let y : ℚ := (N:ℚ)/r
  let z : ℚ := ((x:ℚ)-v)/r
  have hc := Nat.Ioc_filter_modEq_card x (x+N) hr v
  rw [max_eq_left (sub_nonneg.mpr
    (Int.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le (α:=ℚ) |>.mpr (by omega : x ≤ x+N)) (v:ℚ))
      (by positivity))))] at hc
  have hu : ((((x+N:ℕ):ℚ)-v)/r) = z + y := by
    unfold z y
    push_cast
    ring
  rw [hu] at hc
  have hq : |(((Ioc x (x+N)).filter fun n => n ≡ v [MOD r]).card:ℚ) - y| ≤ 1 := by
    rw [← Int.cast_natCast (R:=ℚ),hc,Int.cast_sub]
    change |(⌊z+y⌋:ℚ)-(⌊z⌋:ℚ)-y| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le z,Int.floor_le (z+y),Int.lt_floor_add_one z,
        Int.lt_floor_add_one (z+y)]
  have he := (Rat.cast_le (K:=ℝ)).mpr hq
  unfold y at he
  push_cast at he
  exact he

lemma roots_decomp (hd : 1 ≤ D) (hq : 0 < q) (a N : ℕ) :
    (((Ioc a (a+N)).filter (fun m => q ∣ poly D m)).card:ℝ) =
    ∑ v ∈ range q with q ∣ poly D v,
       (((Ioc a (a+N)).filter fun n => n ≡ v [MOD q]).card:ℝ) := by
  have hr (v : ℕ) : (((Ioc a (a+N)).filter fun n => n ≡ v [MOD q]).card:ℝ) =
      ∑ n ∈ Ioc a (a+N), if n%q = v%q then 1 else 0 := by
    simp only [Nat.ModEq,sum_boole]
    congr 2
  simp_rw [hr]
  rw [sum_comm,←sum_boole]
  refine sum_congr rfl fun n _ => ?_
  have h (v : ℕ) (hv : v ∈ (range q).filter fun v => q ∣ poly D v) :
      (if n%q=v%q then (1:ℝ) else 0) = if n%q=v then 1 else 0 := by
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hv).1)]
  rw [sum_congr rfl h,sum_ite_eq,if_congr
    (show (n%q ∈ (range q).filter fun v => q ∣ poly D v) ↔ q ∣ poly D n by
      simp only [mem_filter,mem_range,Nat.mod_lt n hq,true_and]
      exact poly_congr hd (Nat.mod_modEq n q)) rfl rfl]

lemma interval_error (a : ℕ) (hd : 1 ≤ D) (ho : Odd D) (hq : Squarefree q) (N : ℕ) :
    |(((Ioc a (a+N)).filter (fun m => q ∣ poly D m)).card : ℝ) -
      (N:ℝ)*rhoD (2*D) q| ≤ (gD (2*D) q:ℝ) := by
  have hq' : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  rw [roots_decomp hd hq',rhoD,←linear_classes hd ho hq]
  let A := (range q).filter fun m => q ∣ poly D m
  have h : (N:ℝ)*(A.card/q:ℝ) = ∑ _ ∈ A, (N:ℝ)/q := by
    rw [sum_const,nsmul_eq_mul];ring
  rw [h,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum
    (s:=A) (fun v _ => interval_class hq' a N v)
end
end TwinInverse
end

section
namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)

def rho (k : ℕ) := 1/(k:ℝ)^2

def period (T y : ℝ) := y^2/T^2 - |y|/T + 1/6

lemma rho_nn (k : ℕ) : 0 ≤ rho k := by unfold rho;positivity

lemma b2 (x : ℝ) : bernoulliFun 2 x = x^2 - x + 1/6 := by
  simp [bernoulliFun,Polynomial.bernoulli_def,sum_range_succ,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),bernoulli'_two]
  ring

lemma series (hT : 0 < T) (hy : |u| ≤ T) :
    HasSum (fun k : ℕ => rho k * tone (freq k / T) 0 u)
      (Real.pi^2 * period T u) := by
  have hx : |u/T| ∈ Set.Icc (0:ℝ) 1 :=
    ⟨abs_nonneg _,by rw [abs_div,abs_of_pos hT];exact (div_le_one hT).mpr hy⟩
  have h1 := hasSum_one_div_nat_pow_mul_cos (k:=1) (by decide) hx
  have hb : ((-1:ℝ)^(1+1) * (2*Real.pi)^(2*1)/2/(Nat.factorial (2*1):ℝ)
      * bernoulliFun 2 |u/T|) = Real.pi^2 * period T u := by
    rw [b2,sq_abs,div_pow,abs_div,abs_of_pos hT,period]
    norm_num [Nat.factorial]
    ring_nf
    simp
  rw [←hb]
  refine h1.congr_fun fun k => ?_
  rw [rho,tone,freq,add_zero]
  congr 1
  rw [show 2 * (Real.pi * k / T) * u = 2 * Real.pi * k * (u/T) by ring]
  rcases le_total 0 (u/T) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,mul_neg,Real.cos_neg]

lemma rho_hasSum : HasSum rho (Real.pi^2/6) := by
  simpa [period,tone,div_eq_mul_inv] using series (T:=1) zero_lt_one
    (by norm_num : |(0:ℝ)| ≤ 1)
end
end TwinPower
end

section
namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)

lemma sub_primes (hp : Primes P) (ha : A ⊆ P) : Primes A := fun _ hq => hp _ (ha hq)

lemma factors (h : Primes A) : (value A).primeFactors = A := Nat.primeFactors_prod h

lemma window (h : Primes P) (hl : 0 ≤ L) (hs : ∀ p ∈ P, Real.log p ≤ L) :
    ∑ p ∈ P, Real.log p / p ≤ L+10 := by
  simpa only [sub_zero] using ShiftedPrimeBrun.weighted_window le_rfl hl (s:=P)
    (fun p hp => ⟨h p hp,Real.log_pos (Nat.one_lt_cast.mpr (h p hp).one_lt),hs p hp⟩)

lemma W_value (hp : Primes P) :
    weightW (value P) = ∏ p ∈ P, ((p:ℝ)/(p-1:ℝ)) := by
  rw [weightW,factors hp]
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)

lemma scaled_window (h : Primes P) (hb : 0 < B) (hs : ∀ p ∈ P, Real.log p ≤ B) :
    ∑ p ∈ P, Real.log p / p ≤ 21*B := by
  rcases P.eq_empty_or_nonempty with h0|⟨p,hp⟩
  · rw [h0,sum_empty];positivity
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (h p hp).two_le
  have hl := Real.log_le_log (by norm_num) hp'
  linarith only [hl,hs p hp,window h hb.le hs,Real.log_two_gt_d9]
end
end TwinPower
end

section
namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}

structure Tilt (P : Finset ℕ) (wgt : ℕ → ℝ) (U : ℝ) : Prop where
  ge : ∀ p ∈ P, 1 ≤ wgt p
  bounded : (∑ p ∈ P, (wgt p - 1)/p) ≤ U
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}

def productWt (wgt : ℕ → ℝ) (A : Finset ℕ) := ∏ p ∈ A, wgt p / p
end
end TwinPower
end

section
namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}

structure Range (P : Finset ℕ) (L : ℝ) (N : ℕ) (wgt : ℕ → ℝ) (U : ℝ) : Prop where
  big : 10 ≤ L
  long : 16*L ≤ Real.log N
  prime : Primes P
  high : ∀ p ∈ P, Real.log p ≤ L
  tilt : Tilt P wgt U
end
end TwinPower
end

section
namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}

def boost (B : ℝ) (p : ℕ) :=
  Real.exp (2048 * Real.log p / B) * ((p:ℝ)/(p-1:ℝ))^3

def toll := 14*(Real.pi^2/6) + 16384*Real.exp 4096*42

lemma boost_ge (hp : p.Prime) (hb : 0 < B) : 1 ≤ boost B p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 := Real.log_natCast_nonneg p
  apply one_le_mul_of_one_le_of_one_le
  · rw [Real.one_le_exp_iff]
    positivity
  apply one_le_pow₀
  rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  linarith

lemma boost_bound (ht : 0 < t) (hq : q.Prime) (h : Real.log q ≤ 2*t) :
    (boost t q - 1)/q ≤ 14*rho q + 16384*Real.exp 4096/t*(Real.log q/q) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hp : (0:ℝ) < q := by linarith
  let u := 2048 * Real.log q/t
  have hn : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num)
    (Real.log_natCast_nonneg _)) ht.le
  have hu : u ≤ 4096 := by unfold u;rw [div_le_iff₀ ht];linarith
  have hh : Real.exp u-1 ≤ u * Real.exp 4096 := by
    have hx := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hx
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hn]
  have he : 0 ≤ Real.exp u - 1 := by rw [sub_nonneg,Real.one_le_exp_iff];exact hn
  obtain ⟨h8,h14⟩ := TwinNair.cubic h2
  have hh1 : boost t q - 1 ≤ 14/q + 8*u*Real.exp 4096 := by
    change Real.exp u * ((q:ℝ)/(q-1:ℝ))^3 - 1 ≤ _
    linarith [mul_le_mul_of_nonneg_left h8 he]
  refine (div_le_div_of_nonneg_right hh1 hp.le).trans_eq ?_
  unfold u rho
  field_simp
  ring

lemma boost_tilt (hb : 0 < B) (hp : Primes P) (hh : ∀ p ∈ P, Real.log p ≤ 2*B) :
    Tilt P (boost B) toll := by
  refine ⟨fun p h => boost_ge (hp p h) hb,?_⟩
  refine le_trans (sum_le_sum fun p h => boost_bound hb (hp p h) (hh p h)) ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,toll]
  have h1 := rho_hasSum.summable.sum_le_tsum P (fun p _ => rho_nn p)
  rw [rho_hasSum.tsum_eq] at h1
  refine add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) ?_
  refine (mul_le_mul_of_nonneg_left (scaled_window hp (by positivity) hh)
    (by positivity : 0 ≤ 16384*Real.exp 4096/B)).trans_eq ?_
  field_simp
  ring
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}
open TwinNair (scale size_nonneg eligible eligible_prime scale_pos initial value_dvd)
variable {J : ℕ} {F : Finset ℕ}

def length (x : ℕ) := x^128

structure Frame (x j : ℕ) : Prop where
  large : 100 ≤ Real.log x
  start : 64 ≤ j

lemma Frame.three (h : Frame x j) : 3 ≤ x := by
  have hx := h.large
  rcases eq_or_ne x 0 with rfl | he
  · norm_num at hx
  have hc := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he) : (0:ℝ)<x)
  exact Nat.cast_le.mp (show (↑(3:ℕ):ℝ) ≤ x by push_cast;linarith)

lemma Frame.big (h : Frame x j) : 0 < Real.log x := by linarith [h.large]

lemma Frame.pos (h : Frame x j) : 0 < scale x j :=
  scale_pos (by have := h.three; omega) (by have := h.start; omega)

lemma Frame.bound (h : Frame x j) : scale x j ≤ Real.log x/64 := by
  unfold scale
  exact div_le_div_of_nonneg_left h.big.le (by norm_num) (by exact_mod_cast h.start)

lemma log_length (x : ℕ) : Real.log (length x) = 128 * Real.log x := by
  rw [length,Nat.cast_pow,Real.log_pow]
  norm_num

lemma Frame.valid (h : Frame x j) :
    Range (eligible x j) (Real.log x) (length x) (boost (scale x j)) toll := by
  have hp : Primes (eligible x j) := fun _ hq => eligible_prime hq
  have hu : ∀ p ∈ eligible x j, Real.log p ≤ 2*scale x j := fun _ hq => (mem_filter.mp hq).2
  refine ⟨by linarith [h.large],?_,hp,fun p hq => ?_, boost_tilt h.pos hp hu⟩
  · rw [log_length]
    linarith [h.large]
  linarith [h.bound,h.big,hu p hq]

lemma product_boost (hp : Primes A) (t : ℝ) :
    productWt (boost t) A =
      Real.exp (2048 * size A / t) * weightW (value A)^3 / value A := by
  rw [W_value hp,productWt,prod_div_distrib,←prod_pow,value,Nat.cast_prod,size]
  simp only [boost,prod_mul_distrib,← Real.exp_sum,← sum_div,← mul_sum]

def options (x j : ℕ) := (eligible x j).powerset.filter (fun A => size A ≤ Real.log x/8)

lemma options_sub (ha : A ∈ options x j) : A ⊆ eligible x j :=
  mem_powerset.mp (mem_filter.mp ha).1

lemma options_prime (ha : A ∈ options x j) : Primes A :=
  sub_primes (fun _ hq => eligible_prime hq) (options_sub ha)
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}
open TwinNair (scale size_nonneg eligible eligible_prime scale_pos initial value_dvd)
variable {J : ℕ} {F : Finset ℕ}

structure Piece (x j m : ℕ) (A : Finset ℕ) : Prop where
  front : initial m (scale x j) ⊆ A
  sub : A ⊆ m.primeFactors
  mem : A ∈ options x j

lemma Piece.prime (h : Piece x j m A) : Primes A := options_prime h.mem

lemma Piece.pos (h : Piece x j m A) : 0 < value A := value_pos h.prime

lemma Piece.dvd (h : Piece x j m A) : value A ∣ m := value_dvd h.sub

lemma Piece.limit (h : Piece x j m A) : Real.log (value A) ≤ Real.log x/8 := by
  rw [log_value h.prime]
  exact (mem_filter.mp h.mem).2

lemma Frame.make (h : Frame x j) (ha : initial m (scale x j) ⊆ A)
    (hb : A ⊆ initial m (2*scale x j)) (hc : size A ≤ Real.log x/8) :
    Piece x j m A := by
  refine ⟨ha,hb.trans (filter_subset _ _),mem_filter.mpr ⟨mem_powerset.mpr ?_,hc⟩⟩
  intro q hq
  obtain ⟨hp,hl⟩ := mem_filter.mp (hb hq)
  have hq' := Nat.prime_of_mem_primeFactors hp
  have hle : Real.log q ≤ Real.log x := by linarith [h.bound,h.big]
  have hx := h.three
  have hqx := (Real.log_le_log_iff (Nat.cast_pos.mpr hq'.pos)
    (show (0:ℝ)<x by positivity)).mp hle
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp hqx,hq'⟩,hl⟩

lemma Frame.take (h : Frame x j) (hc : size (initial m (scale x j)) ≤ Real.log x/8) :
    Piece x j m (initial m (scale x j)) :=
  h.make Subset.rfl (TwinNair.initial_anti _ (by linarith [h.pos])) hc

lemma Frame.extend (h : Frame x j) (hj : 64 < j)
    (hc : size (initial m (scale x j)) ≤ Real.log x/8)
    (hd : Real.log x/8 < size (initial m (scale x (j-1)))) :
    ∃ A, Piece x j m A ∧ Real.log x/16 ≤ size A := by
  obtain ⟨hu,hv⟩ := TwinNair.previous_scale x (show 16 < j by omega)
  obtain ⟨A,ha,hb,hl,hh⟩ := TwinNair.select_between (u:=Real.log x/16)
    (TwinNair.initial_anti m hu) (by linarith) (by linarith) (fun q hq =>
      (mem_filter.mp hq).2.trans (hv.trans (by linarith [h.bound,h.big])))
  exact ⟨A,h.make ha (hb.trans (TwinNair.initial_anti m hv)) (by linarith),hl⟩

def Ready (x J : ℕ) := 64 ≤ J ∧ scale x J < Real.log 2

lemma ready (x : ℕ) : ∃ J, Ready x J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 64 (Real.log x / Real.log 2))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hJ
  have h3 : 64 < J := by exact_mod_cast h1
  refine ⟨J,h3.le,?_⟩
  rw [scale, div_lt_iff₀ (by positivity : (0:ℝ) < J),mul_comm]
  exact (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h2

def Paid (x j : ℕ) (A D : Finset ℕ) :=
  j = 64 ∨ Real.log x/16 ≤ size A + size D

theorem Ready.choose (h : Ready x J) (hx : 100 ≤ Real.log x) (m n : ℕ) :
    ∃ j ∈ Icc 64 J, ∃ A D, Piece x j m A ∧ Piece x j n D ∧ Paid x j A D := by
  let S := (Icc 64 J).filter (fun j =>
    size (initial m (scale x j)) ≤ Real.log x/8 ∧
    size (initial n (scale x j)) ≤ Real.log x/8)
  have hi : TwinNair.admissible x J := ⟨by have := h.1;omega,h.2⟩
  have hh : J ∈ S := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,le_rfl⟩,?_⟩
    rw [TwinNair.last_empty hi, TwinNair.last_empty hi]
    simp [size];linarith
  obtain ⟨j,hj,hmin⟩ := exists_min_image S id ⟨J,hh⟩
  obtain ⟨hI,hm,hn⟩ := mem_filter.mp hj
  refine ⟨j,hI,?_⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hI
  have hf : Frame x j := ⟨hx,h1⟩
  rcases eq_or_lt_of_le h1 with he | hl
  · exact ⟨_,_,hf.take hm,hf.take hn,.inl he.symm⟩
  have hp : Real.log x/8 < size (initial m (scale x (j-1))) ∨
      Real.log x/8 < size (initial n (scale x (j-1))) := by
    by_contra! hp
    have hm' : j ≤ j-1 := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩)
    omega
  rcases hp with hp | hp
  · obtain ⟨A,ha,hu⟩ := hf.extend hl hm hp
    exact ⟨_,_,ha,hf.take hn,.inr (hu.trans (le_add_of_nonneg_right (size_nonneg _)))⟩
  obtain ⟨D,hd,hu⟩ := hf.extend hl hn hp
  exact ⟨_,_,hf.take hm,hd,.inr (hu.trans (le_add_of_nonneg_left (size_nonneg _)))⟩
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter (weight_pos weight_one)
open TwinUpper (weightW)
open TwinSmooth (Primes)
open TwinNair (log_value size)
open TwinSelberg (cap cap_log cap_pos below_cap)
variable {wgt : ℕ → ℝ} {U : ℝ} {z : ℕ}
open TwinNair (scale size_nonneg eligible eligible_prime scale_pos initial value_dvd)
variable {J : ℕ} {F : Finset ℕ}

def fee (x j : ℕ) (A : Finset ℕ) := Real.exp (2048 * size A / scale x j)

def overhead := Real.exp (128*64)

lemma overhead_pos : 0 < overhead := Real.exp_pos _

lemma Paid.gain (h : Paid x j A D) (hf : Frame x j) :
    (2:ℝ)^(128*j) ≤ overhead * (fee x j A * fee x j D) := by
  rw [fee,fee,← Real.exp_add,← add_div,← mul_add,overhead,← Real.exp_add]
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) h2 _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  rcases h with he | he
  · have hv := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2048)
      (add_nonneg (size_nonneg A) (size_nonneg D))) hf.pos.le
    subst j
    push_cast
    linarith
  have hl : 128*(j:ℝ) ≤ 2048*(size A + size D)/scale x j := by
    have hj := hf.start
    rw [le_div_iff₀ hf.pos,scale,mul_assoc,mul_div_cancel₀ _ (by positivity : (j:ℝ) ≠ 0)]
    linarith
  linarith

lemma Paid.pay (h : Paid x j A D) (hf : Frame x j) :
    (2:ℝ)^(64*j) ≤ overhead * (1/2:ℝ)^j * (fee x j A * fee x j D) := by
  rw [mul_right_comm overhead,div_pow,one_pow,←div_eq_mul_one_div,le_div_iff₀ (by positivity),
    ←pow_add]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 64*j+j ≤ 128*j)).trans
    (h.gain hf)
end
end TwinPower
end

section
namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter TwinUpper TwinNair TwinProduct
open TwinInverse (interval_error)
variable {D0 R0 c : ℕ}

theorem shifted_sieve (c : ℕ) {D N R : ℕ} (hD : 1 ≤ D) (ho : Odd D) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc c (c+N))
    (hfree : ∀ m ∈ P, ∀ q : ℕ, q.Prime → q ≤ R → q ∣ poly D m → q ∣ D) :
    (P.card : ℝ) ≤ (N : ℝ) * (weightW D * (selbergS (2*D) R)⁻¹) + ((R : ℝ) * (Real.log R + 1)) ^ 2 := by
  let d := 2*D
  have hd : 2 ∣ d := dvd_mul_right 2 D
  have hlg_one : ∀ m ∈ P,
      ∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r = 1 :=
    fun m hm => coeff_one D hR (hfree m hm) hD
  have hlg_le_sum : (P.card : ℝ) ≤
      ∑ m ∈ Finset.Ioc c (c+N),
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r) ^ 2 := by
    have h1 : (P.card : ℝ) = ∑ m ∈ P,
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r) ^ 2 := by
      calc (P.card : ℝ) = ∑ _m ∈ P, (1 : ℝ) := by simp
        _ = ∑ m ∈ P,
              (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r) ^ 2 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hlg_one m hm, one_pow]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => sq_nonneg _)
  have hsq_expand :
      ∑ m ∈ Finset.Ioc c (c+N),
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r) ^ 2 =
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        coeff D R r₁ * coeff D R r₂ *
          (((Finset.Ioc c (c+N)).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) := by
    have hpt : ∀ m ∈ Finset.Ioc c (c+N),
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r) ^ 2 =
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          if Nat.lcm r₁ r₂ ∣ poly D m then coeff D R r₁ * coeff D R r₂ else 0 := by
      intro m _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_filter]
      by_cases h1 : r₁ ∣ poly D m
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        by_cases h2 : r₂ ∣ poly D m
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 ((Nat.dvd_lcm_right r₁ r₂).trans h))]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun r₂ _ => ?_
        rw [if_neg (fun h => h1 ((Nat.dvd_lcm_left r₁ r₂).trans h))]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err :
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        coeff D R r₁ * coeff D R r₂ *
          (((Finset.Ioc c (c+N)).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) ≤
      (N : ℝ) * (weightW D * (selbergS d R)⁻¹) + ((R : ℝ) * (Real.log R + 1)) ^ 2 := by
    have hdecomp :
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          coeff D R r₁ * coeff D R r₂ *
            (((Finset.Ioc c (c+N)).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) =
        (N : ℝ) * (∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            coeff D R r₁ * coeff D R r₂ * rhoD d (Nat.lcm r₁ r₂)) +
          ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            coeff D R r₁ * coeff D R r₂ *
              ((((Finset.Ioc c (c+N)).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) -
                (N : ℝ) * rhoD d (Nat.lcm r₁ r₂)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      ring
    have herr_bound :
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          coeff D R r₁ * coeff D R r₂ *
            ((((Finset.Ioc c (c+N)).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) -
              (N : ℝ) * rhoD d (Nat.lcm r₁ r₂)) ≤
          ((R : ℝ) * (Real.log R + 1)) ^ 2 := by
      calc _ ≤ ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
              refine Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => ?_
              have hr1_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
              have hr2_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
              have hr1_sq := (Finset.mem_filter.mp hr₁).2
              have hr2_sq := (Finset.mem_filter.mp hr₂).2
              have hlcm_sq := squarefree_lcm hr1_sq hr2_sq
              have h1 := coeff_le D hR hr₁
              have h2 := coeff_le D hR hr₂
              have herr := interval_error c hD ho hlcm_sq N
              have hr1_ne : r₁ ≠ 0 := by omega
              have hr2_ne : r₂ ≠ 0 := by omega
              have hg_le : (gD d (Nat.lcm r₁ r₂) : ℝ) ≤ (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
                exact_mod_cast ((Nat.le_mul_of_pos_right _ (gD_pos d (Nat.gcd r₁ r₂))).trans_eq
                  (gD_lcm_mul_gcd hr1_ne hr2_ne)).trans
                    (Nat.mul_le_mul (gD_le_card_divisors hr1_ne) (gD_le_card_divisors hr2_ne))
              calc _ ≤ |coeff D R r₁ * coeff D R r₂ * _| := le_abs_self _
                _ ≤ 1 * 1 * (gD d (Nat.lcm r₁ r₂) : ℝ) := by
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) herr (abs_nonneg _)
                      (by norm_num)
                _ ≤ _ := by simpa using hg_le
        _ = (∑ r ∈ sqfreeUpTo R, (r.divisors.card : ℝ)) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.mul_sum]
        _ ≤ (∑ r ∈ Finset.Icc 1 R, (r.divisors.card : ℝ)) ^ 2 := by
              refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) ?_ 2
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ ((R : ℝ) * (Real.log R + 1)) ^ 2 := by
              refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
                (sum_divisors_card_le R hR) 2
    rw [hdecomp]
    exact add_le_add (mul_le_mul_of_nonneg_left (coeff_bound D hR) (Nat.cast_nonneg N)) herr_bound
  exact hlg_le_sum.trans (hsq_expand.le.trans hmain_err)
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter TwinUpper TwinNair TwinProduct
open TwinInverse (interval_error)
variable {D0 R0 c : ℕ}

lemma high_modulus_error (hx : 2 ≤ x) (hd : 0 < D0) (hD : Real.log D0 ≤ 4*Real.log x/5)
    (ht : 16 ≤ t) (hu : t ≤ Real.log x/64) :
    ((level t:ℝ)*(Real.log (level t)+1))^2 ≤ (x:ℝ)/D0/t^2 := by
  obtain ⟨hr,_,hr'⟩ := level_spec ht
  have hn := Real.log_natCast_nonneg (level t)
  have hp : (0:ℝ) < t := by linarith
  have hk : 0 < level t := hr
  have hf : 0 < Real.log (level t)+1 := by linarith
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity)]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos hp,Real.log_le_sub_one_of_pos hf,hD,ht,hu,hr']

theorem shifted_bound (c : ℕ) (hx : 2 ≤ x) (hd : 0 < D0) (ho : Odd D0)
    (hD : Real.log D0 ≤ 4*Real.log x/5) (ht : 0 < t) (hu : t ≤ Real.log x/64)
    (P : Finset ℕ) (hP : P ⊆ Ioc c (c+3*x/D0))
    (hf : ∀ w ∈ P, ∀ q : ℕ, q.Prime → Real.log q ≤ t/2 → q ∣ poly D0 w → q ∣ D0) :
    (P.card:ℝ) ≤ 800*x*(weightW D0)^3/(D0*t^2) := by
  have hw := weight_one D0
  have hwp := weight_pos D0
  have h3 : ((3*x/D0:ℕ):ℝ) ≤ 3*x/(D0:ℝ) := by
    simpa using (Nat.cast_div_le (α:=ℝ) (m:=3*x) (n:=D0))
  have hw3 := one_le_pow₀ (n:=3) hw
  rcases le_total t 16 with ht'|ht'
  · have h1 := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hP)
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h1
    refine (h1.trans h3).trans ?_
    field_simp
    nlinarith [sq_nonneg (16-t)]
  obtain ⟨hz,_,hz'⟩ := level_spec ht'
  have h1 := shifted_sieve c hd ho hz P hP fun w hw q hq hq' =>
    hf w hw q hq ((Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hq')).trans hz')
  refine h1.trans ((add_le_add (mul_le_mul h3 (level_control hd ho ht')
    (mul_nonneg hwp.le (inv_nonneg.mpr (selbergS_pos (dvd_mul_right 2 D0) hz).le))
    (by positivity)) (high_modulus_error hx hd hD ht' hu)).trans ?_)
  field_simp
  linarith
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter TwinUpper TwinNair TwinProduct
open TwinInverse (interval_error)
variable {D0 R0 c : ℕ}

lemma translate (D0 c R0 : ℕ) :
    ∃ k : ℕ, ∀ q : ℕ, q.Prime → q ≤ R0 → ¬q ∣ D0 → D0*k ≡ c+2 [MOD q] := by
  let P := R0.primesLE.filter fun q => ¬q ∣ D0
  let E := ∏ q ∈ P, q
  have hp : ∀ q ∈ P, Nat.Prime q := fun q hq => (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
  have hc : D0.Coprime E := Nat.coprime_prod_right_iff.mpr fun q hq =>
    ((hp q hq).coprime_iff_not_dvd.mpr (mem_filter.mp hq).2).symm
  have he : 0 < E := prod_pos fun q hq => (hp q hq).pos
  have : NeZero E := ⟨he.ne'⟩
  let u := ZMod.unitOfCoprime D0 hc
  let k := ((↑(u⁻¹) : ZMod E) * ↑(c+2:ℕ)).val
  have hk : D0*k ≡ c+2 [MOD E] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,← ZMod.coe_unitOfCoprime D0 hc]
    unfold k
    rw [ZMod.natCast_zmod_val,← mul_assoc,Units.mul_inv,one_mul]
  exact ⟨k,fun q hq hq' hnd => hk.of_dvd (dvd_prod_of_mem (fun i => i)
    (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq',hq⟩,hnd⟩))⟩

def index (D0 k n : ℕ) := k + n / D0

lemma shift_inj (hc : m % D0 = n % D0) (he : index D0 k m = index D0 k n) : m = n := by
  have h : m / D0 = n / D0 := Nat.add_left_cancel he
  exact (Nat.mod_add_div m D0).symm.trans (by rw [hc,h,Nat.mod_add_div])

lemma shift_bad (hd : 1 ≤ D0) (hc : n % D0 = c) (hs : D0*k ≡ c+2 [MOD q])
    (hb : q ∣ poly D0 (index D0 k n)) :
    q ∣ n*(n+2) := by
  have h : D0*(index D0 k n) ≡ n+2 [MOD q] := by
    rw [index,mul_add]
    refine (hs.add_right _).trans ?_
    rw [← hc,add_right_comm,Nat.mod_add_div]
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hh
  rw [poly_mod hd,hh,add_sub_cancel_right] at hb
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,← hh,
    mul_left_comm,mul_comm (n:ZMod q),hb,mul_zero]
end
end TwinPower

namespace TwinPower
open Finset Filter ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {a b d e j k m n p q r x y N H : ℕ} {u v w t s T R L B C : ℝ}
variable {A D P : Finset ℕ}
open TwinCenter (cut)
open TwinNair (value value_pos)
open TwinSmooth (M tone freq)
open TwinCenter TwinUpper TwinNair TwinProduct
open TwinInverse (interval_error)
variable {D0 R0 c : ℕ}

theorem column (hf : Frame x j) (hd : 0 < D0) (ho : Odd D0)
    (hD : Real.log D0 ≤ 4*Real.log x/5) (P : Finset ℕ)
    (hp : ∀ n ∈ P, x < n ∧ n ≤ 3*x)
    (hc : ∀ m ∈ P, ∀ n ∈ P, m ≡ n [MOD D0])
    (hb : ∀ n ∈ P, ∀ q : ℕ, q.Prime → Real.log q ≤ scale x j →
      q ∣ n*(n+2) → q ∣ D0) :
    (P.card:ℝ) ≤ 800*x*(weightW D0)^3/(D0*(scale x j)^2) := by
  have hx := hf.three
  have hdx : D0 ≤ x := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    linarith [hf.big]
  rcases P.eq_empty_or_nonempty with h0|⟨m,hm⟩
  · rw [h0,card_empty,Nat.cast_zero]
    have := weight_pos D0
    positivity
  obtain ⟨k,hk⟩ := translate D0 (m%D0) x
  have hi : Set.InjOn (index D0 k) ↑P := fun u hu v hv he =>
    shift_inj (hc u hu v hv) he
  rw [← card_image_of_injOn hi]
  refine shifted_bound k (by omega) hd ho hD hf.pos hf.bound _ ?_ ?_
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hu⟩ := hp n hn
    exact mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right (Nat.div_pos (by omega) hd),
      Nat.add_le_add_left (Nat.div_le_div_right hu) k⟩
  intro a ha q hq hq' he
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
  by_contra hnq
  have hqx : q ≤ x := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [← Real.log_le_log_iff (Nat.cast_pos.mpr hq.pos) (by positivity)]
    linarith [hf.bound,hf.big]
  exact hnq (hb n hn q hq (by linarith [hf.pos])
    (shift_bad hd (hc n hn m hm) (hk q hq hqx hnq) he))

lemma mod_pair (h : a.Coprime b) (ha : a ∣ m) (ha' : a ∣ n)
    (hb : b ∣ m+2) (hb' : b ∣ n+2) : m ≡ n [MOD a*b] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  constructor
  · exact (Nat.mod_eq_zero_of_dvd ha).trans (Nat.mod_eq_zero_of_dvd ha').symm
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
    ((Nat.mod_eq_zero_of_dvd hb).trans (Nat.mod_eq_zero_of_dvd hb').symm)
end
end TwinPower
end

section
namespace TwinPlateau
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P I M A : Finset ℕ} {n p d a b m q x j k : ℕ}
variable {L r c t u v w y z ε δ β : ℝ}
variable {S W : Finset ℕ} {a b d e : ℕ} {s R : ℝ}
open TwinCenter (cut)
open TwinDual (odds)
variable {i : Bool}
open TwinSmooth (M_rad prime_set)
open TwinNair (value)
open TwinSelberg (cap cap_pos cap_log below_cap)
open TwinPower (Frame)
open TwinUpper (weightW)

lemma cut_flat (hm : 1 < m) (ht : Real.log m ≤ t) (hu : Real.log m ≤ u) :
    cut m t = cut m u := by
  have hz : ∑ d ∈ m.divisors, (μ d:ℝ) = 0 := by
    rw [←Int.cast_sum,←coe_mul_zeta_apply,moebius_mul_coe_zeta]
    simp [hm.ne']
  apply sub_eq_zero.mp
  rw [cut,cut,←sum_sub_distrib]
  have h : (∑ d ∈ m.divisors, (μ d:ℝ)*(t-u)) = 0 := by rw [←sum_mul,hz,zero_mul]
  refine Eq.trans (sum_congr rfl ?_) h
  intro d hd
  have h1 : Real.log d ≤ Real.log m :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1))
  rw [max_eq_left (sub_nonneg.mpr (h1.trans ht)),max_eq_left (sub_nonneg.mpr (h1.trans hu))]
  ring
end
end TwinPlateau
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}

/-- Simultaneous selection of the small prime factors of the two entries.
There is no squarefree hypothesis on either entry. -/

structure Cell (x j n : ℕ) (A D : Finset ℕ) : Prop where
  mem : n ∈ odds x
  fst : Piece x j n A
  snd : Piece x j (n+2) D
  paid : Paid x j A D

lemma Cell.range (h : Cell x j n A D) : x < n ∧ n ≤ 2*x :=
  mem_Ioc.mp (mem_filter.mp h.mem).1

lemma Cell.co (h : Cell x j n A D) : (value A).Coprime (value D) :=
  (show n.Coprime (n+2) by
    simpa using (Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr
      (mem_filter.mp h.mem).2))).of_dvd h.fst.dvd h.snd.dvd

lemma Cell.odd (h : Cell x j n A D) : Odd (value A * value D) :=
  ((mem_filter.mp h.mem).2.of_dvd_nat h.fst.dvd).mul
    ((shift_odd (mem_filter.mp h.mem).2).of_dvd_nat h.snd.dvd)

lemma Cell.covers (h : Cell x j n A D) (hp : p.Prime) (hl : Real.log p ≤ scale x j)
    (hd : p ∣ n*(n+2)) : p ∣ value A * value D := by
  have := h.range
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q : ℕ => q)
      (h.fst.front (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h1,by omega⟩,hl⟩))) _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q)
    (h.snd.front (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h2,by omega⟩,hl⟩))) _

lemma cell_bound (hf : Frame x j) (hc : ∀ n ∈ P, Cell x j n A D) :
    (P.card:ℝ) ≤ 800*x*(weightW (value A) * weightW (value D))^3 /
      ((value A:ℝ) * value D * (scale x j)^2) := by
  have ha := weight_pos (value A)
  have hd := weight_pos (value D)
  rcases P.eq_empty_or_nonempty with h0|⟨n,hn⟩
  · rw [h0,card_empty,Nat.cast_zero];positivity
  have h := hc n hn
  have h1 := h.fst.pos
  have h2 := h.snd.pos
  have hw : weightW (value A * value D) = weightW (value A) * weightW (value D) := by
    rw [weightW,Nat.primeFactors_mul h1.ne' h2.ne',
      prod_union ((Nat.disjoint_primeFactors h1.ne' h2.ne').mpr h.co)]
    rfl
  rw [←hw,←Nat.cast_mul]
  refine column hf (by positivity) h.odd ?_ P ?_ ?_ ?_
  · rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    linarith [h.fst.limit,h.snd.limit,hf.big]
  · intro b hb
    have := (hc b hb).range
    omega
  · exact fun b hb a ha => mod_pair h.co (hc b hb).fst.dvd (hc a ha).fst.dvd
      (hc b hb).snd.dvd (hc a ha).snd.dvd
  exact fun b hb _ hp hu hv => (hc b hb).covers hp hu hv

lemma count_rest (hf : Frame x j) (hp : Piece x j m A)
    (hm : 0 < m) (hh : m ≤ 3*x) :
    (m.primeFactors \ A).card ≤ 2*j := by
  have h1 : ((m.primeFactors \ A).card:ℝ)*scale x j ≤ size (m.primeFactors \ A) := by
    have hsmall : ∀ p ∈ m.primeFactors \ A, scale x j ≤ Real.log p := by
      intro p h
      exact le_of_not_ge (fun he => (mem_sdiff.mp h).2
        (hp.front (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)))
    simpa [size] using sum_le_sum hsmall
  have h2 := size_le hm (show m.primeFactors \ A ⊆ m.primeFactors from sdiff_subset)
  have h3 : Real.log m ≤ 2*Real.log x := by
    have := hf.three
    have hv := Real.log_le_log (Nat.cast_pos.mpr hm : (0:ℝ) < m) (Nat.cast_le.mpr hh)
    linarith [TwinCenter.log_3x (by omega : 0 < x),hf.large]
  have he := h1.trans (h2.trans h3)
  have hj := hf.start
  rw [scale,← mul_div_assoc, div_le_iff₀ (by positivity),mul_right_comm] at he
  have hv := (mul_le_mul_iff_left₀ hf.big).mp he
  exact_mod_cast hv

def work (w : ℕ → ℝ) (A : Finset ℕ) := ∏ q ∈ A, w q

lemma work_nn (hw : bounded w) (ha : Primes A) : 0 ≤ work w A :=
  prod_nonneg fun _ hq => (hw _ (ha _ hq)).1

lemma kept (hf : Frame x j) (hp : Piece x j m A) (hw : bounded w)
    (hm : 0 < m) (hh : m ≤ 3*x) :
    W w m ≤ (4:ℝ)^(2*j) * work w A := by
  rw [W,←prod_sdiff hp.sub]
  refine mul_le_mul_of_nonneg_right ?_ (work_nn hw hp.prime)
  have ht : (∏ q ∈ m.primeFactors \ A, w q) ≤
      ∏ _q ∈ m.primeFactors \ A, (4:ℝ) :=
    prod_le_prod (fun _ hq => (hw _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)).1)
      (fun _ hq => (hw _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)).2)
  rw [prod_const] at ht
  exact ht.trans (pow_le_pow_right₀ (by norm_num) (count_rest hf hp hm hh))
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}

def ticket (x j : ℕ) (w : ℕ → ℝ) (A : Finset ℕ) :=
  ∏ p ∈ A, (boost (scale x j) p * w p) / p

lemma ticket_eq (ha : Primes A) (x j : ℕ) (w : ℕ → ℝ) :
    ticket x j w A =
      (fee x j A * weightW (value A)^3 / value A) * work w A := by
  rw [ticket,work,fee,←product_boost ha,TwinPower.productWt,←prod_mul_distrib]
  exact prod_congr rfl fun p _ => by ring

lemma ticket_nn (hf : Frame x j) (hw : bounded w) (ha : Primes A) :
    0 ≤ ticket x j w A := by
  apply prod_nonneg
  intro p hp
  have h := ha p hp
  exact div_nonneg (mul_nonneg (zero_le_one.trans (boost_ge h hf.pos)) (hw p h).1)
    (Nat.cast_nonneg _)

lemma prices (hf : Frame x j) (hw : bounded w) :
    ∑ p ∈ eligible x j, boost (scale x j) p * w p / p ≤ harmonic w x + 4*toll := by
  have hu := hf.valid.tilt
  have h1 : (∑ p ∈ eligible x j, w p / p) ≤ harmonic w x := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    exact fun p h _ => div_nonneg (hw p (Nat.mem_primesLE.mp h).2).1 (Nat.cast_nonneg _)
  refine le_trans ?_ (add_le_add h1 (mul_le_mul_of_nonneg_left hu.bounded (by norm_num :
    (0:ℝ) ≤ 4)))
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  have hb := mul_le_mul_of_nonneg_left (hw _ (eligible_prime h)).2 (sub_nonneg.mpr (hu.ge p h))
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (Nat.cast_nonneg (α:=ℝ) p)

lemma ticket_sum (hf : Frame x j) (hw : bounded w) :
    ∑ A ∈ options x j, ticket x j w A ≤ Real.exp (harmonic w x + 4*toll) := by
  have ha : ∑ A ∈ options x j, ticket x j w A ≤
      ∑ A ∈ (eligible x j).powerset, ticket x j w A :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ h _ => ticket_nn hf hw (fun _ hq => eligible_prime (mem_powerset.mp h hq))
  refine ha.trans ?_
  unfold ticket
  rw [← prod_one_add]
  refine le_trans ?_ (Real.exp_le_exp.mpr (prices hf hw))
  rw [Real.exp_sum]
  refine prod_le_prod ?_ ?_
  · intro p hp
    have hh := eligible_prime hp
    have h1 := zero_le_one.trans (boost_ge hh hf.pos)
    have h2 := (hw p hh).1
    positivity
  intro p hp
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma cost_decay (j : ℕ) :
    (j:ℝ)^2 * ((4:ℝ)^(2*j) * 4^(2*j)) ≤ 2^(64*j) := by
  have hj : (j:ℝ) ≤ 2^j := by
    have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) j
    rw [show (1:ℝ)+1=2 by norm_num] at h
    linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) hj 2)
    (by positivity : (0:ℝ) ≤ 4^(2*j) * 4^(2*j))).trans ?_
  rw [show (4:ℝ)=2^2 by norm_num, ←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}

def feeScale (x j : ℕ) := 800*(x:ℝ)/(Real.log x)^2 * overhead * (1/2:ℝ)^j

lemma feeScale_nn (x j : ℕ) : 0 ≤ feeScale x j := by
  have := TwinPower.overhead_pos
  unfold feeScale
  positivity

lemma spent (hf : Frame x j) (hp : Paid x j A D) (ha : Primes A) (hd : Primes D)
    (hw : bounded f) (hg : bounded g) :
    800*x*(weightW (value A) * weightW (value D))^3 /
        ((value A:ℝ) * value D * (scale x j)^2) *
      ((4^(2*j) * work f A) * (4^(2*j)*work g D)) ≤
      feeScale x j * (ticket x j f A * ticket x j g D) := by
  have hj := hf.start
  have hl := hf.big
  have h1 := value_pos ha
  have h2 := value_pos hd
  have h3 := work_nn hw ha
  have h4 := work_nn hg hd
  have h5 := weight_pos (value A)
  have h6 := weight_pos (value D)
  let b := 800*x/(Real.log x)^2 *
    ((weightW (value A)^3 / value A * work f A) *
     (weightW (value D)^3 / value D * work g D))
  have hb : 0 ≤ b := by unfold b; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ((cost_decay j).trans (hp.pay hf)) hb).trans_eq ?_)
  · unfold b scale
    exact le_of_eq (by field_simp)
  rw [feeScale,ticket_eq ha,ticket_eq hd]
  unfold b
  ring

def total (x j : ℕ) (f g : ℕ → ℝ) (A D : Finset ℕ) :=
  ∑ n ∈ odds x with Cell x j n A D, W f n * W g (n+2)

lemma cell_cost (hf : Frame x j) (ha : A ∈ options x j) (hd : D ∈ options x j)
    (hw : bounded f) (hg : bounded g) :
    total x j f g A D ≤ feeScale x j * (ticket x j f A * ticket x j g D) := by
  have h1 := options_prime ha
  have h2 := options_prime hd
  let U := (odds x).filter fun n => Cell x j n A D
  have hu : ∀ n ∈ U, Cell x j n A D := fun _ hn => (mem_filter.mp hn).2
  rcases U.eq_empty_or_nonempty with h0|⟨b,hb⟩
  · exact (show total x j f g A D = 0 from sum_eq_zero (fun n hn => (notMem_empty _
      (h0 ▸ (show n ∈ U from hn))).elim)).le.trans
      (mul_nonneg (feeScale_nn x j) (mul_nonneg (ticket_nn hf hw h1) (ticket_nn hf hg h2)))
  have hc : total x j f g A D ≤ ∑ _n ∈ U, (4^(2*j)*work f A)*(4^(2*j)*work g D) := by
    refine sum_le_sum fun n hn => ?_
    have h := hu n hn
    have := h.range
    have := hf.three
    exact mul_le_mul (kept hf h.fst hw (by omega) (by omega))
      (kept hf h.snd hg (by omega) (by omega)) (W_nn hg _) (by
        have := work_nn hw h1
        positivity)
  rw [sum_const,nsmul_eq_mul] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_right (cell_bound hf hu) ?_).trans
    (spent hf (hu b hb).paid h1 h2 hw hg))
  have := work_nn hw h1
  have := work_nn hg h2
  positivity

def layer (x j : ℕ) (f g : ℕ → ℝ) :=
  ∑ A ∈ options x j, ∑ D ∈ options x j, total x j f g A D

lemma layer_cost (hf : Frame x j) (hw : bounded f) (hg : bounded g) :
    layer x j f g ≤ feeScale x j *
      (Real.exp (harmonic f x + 4*toll) * Real.exp (harmonic g x + 4*toll)) := by
  refine le_trans (sum_le_sum (fun A ha => sum_le_sum (fun D hd =>
    cell_cost hf ha hd hw hg))) ?_
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ticket_sum hf hw) (ticket_sum hf hg)
    (sum_nonneg fun _ h => ticket_nn hf hg (options_prime h)) (Real.exp_pos _).le)
    (feeScale_nn _ _)
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}

lemma layer_cover (h : Ready x J) (hx : 100 ≤ Real.log x) (hw : bounded f)
    (hg : bounded g) :
    ∑ n ∈ odds x, W f n * W g (n+2) ≤ ∑ j ∈ Icc 64 J, layer x j f g := by
  let F (j n : ℕ) := ∑ A ∈ options x j, ∑ D ∈ options x j,
    if Cell x j n A D then W f n * W g (n+2) else 0
  have he (j : ℕ) : layer x j f g = ∑ n ∈ odds x, F j n := by
    simp only [layer,total,sum_filter]
    conv_rhs =>
      unfold F
      rw [sum_comm]
      arg 2
      ext A
      rw [sum_comm]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  have h0 (j : ℕ) (A D : Finset ℕ) :
      0 ≤ if Cell x j n A D then W f n * W g (n+2) else 0 := by
    split
    · exact mul_nonneg (W_nn hw _) (W_nn hg _)
    exact le_rfl
  obtain ⟨j,hj,A,D,ha,hd,hc⟩ := h.choose hx n (n+2)
  have h1 : Cell x j n A D := ⟨hn,ha,hd,hc⟩
  refine le_trans ?_ (single_le_sum (f:=fun i => F i n) (fun i _ =>
    sum_nonneg fun A _ => sum_nonneg fun D _ => h0 i A D) hj)
  unfold F
  refine le_trans ?_ (single_le_sum (fun A _ => sum_nonneg fun D _ => h0 j A D) ha.mem)
  exact (if_pos h1).symm.le.trans (single_le_sum (fun D _ => h0 j A D) hd.mem)

lemma half_sum (P : Finset ℕ) : ∑ j ∈ P, (1/2:ℝ)^j ≤ 2 := by
  obtain ⟨b,hb⟩ := P.bddAbove
  refine le_trans (b:=∑ j ∈ Ico 0 (b+1), (1/2:ℝ)^j)
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) ?_
  · exact fun j hj => mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (hb hj)⟩
  exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)

def cPair := 1600*overhead*Real.exp (8*toll)

lemma cPair_pos : 0 < cPair := by
  have := TwinPower.overhead_pos
  unfold cPair
  positivity

/-- A uniform multiplicative upper sieve on the odd pair n and n+2.
Each distinct prime contributes exactly once, even at prime powers. -/

theorem majorant (hx : 100 ≤ Real.log x) (hw : bounded f) (hg : bounded g) :
    ∑ n ∈ odds x, W f n * W g (n+2) ≤
      cPair * x / (Real.log x)^2 * Real.exp (harmonic f x + harmonic g x) := by
  obtain ⟨J,hj⟩ := TwinPower.ready x
  refine (layer_cover hj hx hw hg).trans ((sum_le_sum (fun j h =>
    layer_cost (show Frame x j from ⟨hx,(mem_Icc.mp h).1⟩) hw hg)).trans ?_)
  have h0 := TwinPower.overhead_pos
  rw [←sum_mul]
  simp only [feeScale,←mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half_sum (Icc 64 J)) (by positivity)) (by positivity)) ?_
  rw [cPair,←Real.exp_add,show harmonic f x+4*toll+(harmonic g x+4*toll) =
    8*toll+(harmonic f x+harmonic g x) by ring,Real.exp_add]
  exact le_of_eq (by ring)
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}
open TwinSelberg (cap cap_log cap_pos below_cap)
open TwinCenter (primeRecip balance reciprocal_bound)

def band (x j : ℕ) := Real.log x / (2:ℝ)^j

def slope (x j p : ℕ) := 2 * min 1 (Real.log p / band x j)

lemma band_pos (hx : 0 < Real.log x) (j : ℕ) : 0 < band x j :=
  div_pos hx (by positivity)

lemma slope_bound (x j : ℕ) : bounded (slope x j) := by
  intro p hp
  have h0 := Real.log_natCast_nonneg p
  have h1 : 0 ≤ band x j := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  refine ⟨mul_nonneg (by norm_num) (le_min zero_le_one (div_nonneg h0 h1)),?_⟩
  unfold slope
  linarith [min_le_left (1:ℝ) (Real.log p / band x j)]

lemma slope_cost (x j : ℕ) (P : Finset ℕ) :
    ∑ p ∈ P, slope x j p / p ≤ 2 * ∑ p ∈ P, 1/(p:ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg _)

lemma small_cost (hx : 0 < Real.log x) (j : ℕ) :
    ∑ p ∈ (cap (band x j)).primesLE, slope x j p / p ≤ 42 := by
  have hb := band_pos hx j
  have hv := TwinPower.scaled_window
    (P:=(cap (band x j)).primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2) hb
    fun _ h => (below_cap (Nat.mem_primesLE.mp h).2.pos).mp (Nat.mem_primesLE.mp h).1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (by positivity :
    (0:ℝ) ≤ 2/band x j)).trans_eq (by field_simp;ring))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold slope
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg (α:=ℝ) p)).trans_eq ?_
  ring

lemma logBand (hx : 0 < Real.log x) (j : ℕ) :
    Real.log (band x j) = Real.log (Real.log x) - j*Real.log 2 := by
  rw [band,Real.log_div hx.ne' (by positivity),Real.log_pow]

lemma big_cost (hx : 0 < Real.log x) (hb : 2 ≤ band x j) :
    harmonic (slope x j) x ≤ 60 + 2*(j:ℝ)*Real.log 2 := by
  let y := cap (band x j)
  have ha : 2 ≤ y := (below_cap (by decide : 0 < 2)).mpr
    (by push_cast; linarith [Real.log_two_lt_d9])
  have hy : y ≤ x := (below_cap (cap_pos (band_pos hx j).le)).mp le_rfl |>.trans
    (show band x j ≤ Real.log x from div_le_self hx.le (one_le_pow₀ (by norm_num)))
    |> fun h => (Nat.cast_le (α:=ℝ)).mp ((Real.log_le_log_iff
      (Nat.cast_pos.mpr (by omega : 0 < y)) (by
        have : x ≠ 0 := by intro h0; simp [h0] at hx
        positivity)).mp h)
  have hd : y.primesLE ⊆ x.primesLE := Nat.primesLE_mono hy
  have hsub : ∑ p ∈ x.primesLE \ y.primesLE, 1/(p:ℝ) = primeRecip x - primeRecip y :=
    eq_sub_of_add_eq (sum_sdiff hd)
  have hc : 1 ≤ Real.log y := by
    have := (cap_log (band_pos hx j).le).2
    unfold y;linarith
  have h1 : band x j ≤ 2*Real.log y := by
    have ht : band x j - Real.log y ≤ 1 := (cap_log (band_pos hx j).le).2
    linarith
  have h2 := Real.log_le_log (band_pos hx j) h1
  rw [logBand hx,Real.log_mul (by norm_num) (by linarith)] at h2
  have hv := TwinLinear.recip_delta ha hy
  have h3 : 8/Real.log y ≤ 8 := div_le_self (by norm_num) hc
  rw [TwinNair.harmonic,←sum_sdiff hd]
  have h4 := slope_cost x j (x.primesLE \ y.primesLE)
  rw [hsub] at h4
  have hv' : (∑ p ∈ y.primesLE, slope x j p / p) ≤ 42 := small_cost hx j
  linarith only [hv',h4,h3,hv,h2,Real.log_two_lt_d9]

def reserve := 60 + 2*|balance 2|

theorem slope_mass (hx : 100 ≤ Real.log x) (j : ℕ) :
    harmonic (slope x j) x ≤ reserve + 2*(j:ℝ)*Real.log 2 := by
  have hl : 0 < Real.log x := by linarith
  rcases le_or_gt 2 (band x j) with hh|hh
  · unfold reserve
    linarith [big_cost hl hh,abs_nonneg (balance 2)]
  have hf : Frame x 64 := ⟨hx,le_rfl⟩
  have hp := reciprocal_bound (show 2 ≤ x by have := hf.three;omega)
  have h := Real.log_le_log (band_pos hl j) hh.le
  rw [logBand hl] at h
  have ht : harmonic (slope x j) x ≤ 2 * primeRecip x := slope_cost x j x.primesLE
  unfold reserve
  linarith [Real.log_two_lt_d9,le_abs_self (balance 2)]
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}
open TwinSelberg (cap cap_log cap_pos below_cap)
open TwinCenter (primeRecip balance reciprocal_bound)

def feeAt (x j m : ℕ) := (1/8:ℝ)^j * W (slope x j) m

def allowance (x m : ℕ) := ∑ j ∈ range (x+2), feeAt x j m

lemma feeAt_nn (x j m : ℕ) : 0 ≤ feeAt x j m :=
  mul_nonneg (by positivity) (W_nn (slope_bound x j) m)

lemma allowance_nn (x m : ℕ) : 0 ≤ allowance x m :=
  sum_nonneg fun _ _ => feeAt_nn ..

lemma allowance_ge (hj : j ≤ x+1) (m : ℕ) : feeAt x j m ≤ allowance x m :=
  single_le_sum (f:=fun i => feeAt x i m) (fun _ _ => feeAt_nn ..)
    (mem_range.mpr (by omega : j < x+2))

lemma band_charge (hx : 100 ≤ Real.log x) (j : ℕ) :
    (1/8:ℝ)^j * Real.exp (harmonic (slope x j) x) ≤
      Real.exp reserve * (1/2:ℝ)^j := by
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (slope_mass hx j))
    (by positivity : (0:ℝ) ≤ (1/8:ℝ)^j)).trans_eq ?_
  rw [Real.exp_add,show 2*(j:ℝ)*Real.log 2 = ((2*j:ℕ):ℝ)*Real.log 2 by push_cast;ring,
    Real.exp_nat_mul,Real.exp_log (by norm_num),pow_mul,mul_left_comm,←mul_pow]
  norm_num

def funds (x : ℕ) := cPair * x / (Real.log x)^2 * Real.exp reserve^2

lemma funds_nn (x : ℕ) : 0 ≤ funds x := by
  have := cPair_pos
  unfold funds
  positivity

lemma joint_fee (hx : 100 ≤ Real.log x) (i j : ℕ) :
    ∑ n ∈ odds x, feeAt x i n * feeAt x j (n+2) ≤
      funds x * ((1/2:ℝ)^i * (1/2:ℝ)^j) := by
  have h := majorant hx (slope_bound x i) (slope_bound x j)
  have h1 := band_charge hx i
  have h2 := band_charge hx j
  have h3 := cPair_pos
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ cPair * x / (Real.log x)^2)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ (1/8:ℝ)^i * (1/8:ℝ)^j)).trans ?_)
  · rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun n _ => by unfold feeAt;ring)
  rw [Real.exp_add]
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · ring
  unfold funds
  ring

def jointC := 4*cPair*Real.exp reserve^2

theorem joint_allowance (hx : 100 ≤ Real.log x) :
    ∑ n ∈ odds x, allowance x n * allowance x (n+2) ≤
      jointC * x / (Real.log x)^2 := by
  have he (n : ℕ) : allowance x n * allowance x (n+2) =
      ∑ i ∈ range (x+2), ∑ j ∈ range (x+2), feeAt x i n * feeAt x j (n+2) := by
    simp only [allowance,←mul_sum,←sum_mul]
  simp_rw [he]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => joint_fee hx i j))) ?_
  simp only [←mul_sum,←sum_mul]
  rw [←sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
    (half_sum (range (x+2))) 2) (funds_nn x)).trans_eq ?_
  unfold funds jointC
  ring
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinPower (Frame Piece Paid Ready options options_sub options_prime fee overhead boost boost_ge boost_tilt toll product_boost column mod_pair)
open TwinSmooth (Primes)
open TwinNair (value value_pos size size_le W W_nn bounded scale eligible eligible_prime harmonic)
open TwinCenter (weight_pos)
open TwinUpper (weightW)
open TwinDual (odds shift_odd)
variable {w f g : ℕ → ℝ}
open TwinSelberg (cap cap_log cap_pos below_cap)
open TwinCenter (primeRecip balance reciprocal_bound)

def part (x p : ℕ) := Real.log p / Real.log x

def thin (x j m : ℕ) := m.primeFactors.filter fun p : ℕ => Real.log p ≤ band x j

lemma part_nn (x p : ℕ) : 0 ≤ part x p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma last_band (hx : 0 < Real.log x) (m : ℕ) :
    thin x (x+1) m = ∅ := by
  have h2 : (x:ℝ) ≤ 2^x := by
    have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) x
    rw [show (1:ℝ)+1=2 by norm_num] at h
    linarith
  have h : x ≠ 0 := fun he => by simp [he] at hx
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < x by positivity)
  have hb : band x (x+1) ≤ 1/2 := by
    rw [band,pow_succ,div_le_iff₀ (by positivity)];linarith
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
  linarith [Real.log_two_gt_d9]

lemma choose_three (hx : 0 < Real.log x) (m : ℕ) :
    ∃ j ≤ x+1, ∃ A ⊆ m.primeFactors, A.card ≤ 3 ∧ (j=0 ∨ A.card = 3) ∧
      thin x j m ⊆ A ∧ ∀ p ∈ A, Real.log p ≤ 2*band x j := by
  let S := (range (x+2)).filter fun i => (thin x i m).card ≤ 3
  have h0 : x+1 ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (by omega),by rw [last_band hx];simp⟩
  obtain ⟨j,hj,hl⟩ := exists_min_image S id ⟨_,h0⟩
  have hle : j ≤ x+1 := hl _ h0
  have hu := (mem_filter.mp hj).2
  refine ⟨j,hle,?_⟩
  rcases j with _|j
  · refine ⟨thin x 0 m,filter_subset _ _,hu,.inl rfl,Subset.rfl,fun p h => ?_⟩
    linarith [(mem_filter.mp h).2,band_pos hx 0]
  have he : 2*band x (j+1) = band x j := by
    rw [band,band,pow_succ];field_simp
  have hc : 3 ≤ (thin x j m).card := by
    by_contra! h
    have hi : j+1 ≤ j := hl j (mem_filter.mpr ⟨mem_range.mpr (by omega),h.le⟩)
    omega
  have hs : thin x (j+1) m ⊆ thin x j m := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h1,by linarith [band_pos hx (j+1)]⟩
  obtain ⟨A,ha,hb,hc'⟩ := exists_subsuperset_card_eq hs hu hc
  exact ⟨A,hb.trans (filter_subset _ _),hc'.le,.inr hc',ha,
    fun p h => ((mem_filter.mp (hb h)).2).trans_eq he.symm⟩

lemma piece_part (hx : 0 < Real.log x) (hp : Real.log p ≤ 2*band x j) :
    part x p ≤ (2/(2:ℝ)^j) * min 1 (Real.log p / band x j) := by
  rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2/2^j),mul_one]
  apply le_min
  · rw [part,div_le_iff₀ hx]
    exact hp.trans_eq (by unfold band;ring)
  have h0 := part_nn x p
  have he : 2/2^j * (Real.log p / band x j) = 2 * part x p := by
    unfold part band
    field_simp
  linarith

lemma charge_three (hx : 0 < Real.log x) (m : ℕ) :
    ∃ A ⊆ m.primeFactors, A.card ≤ 3 ∧
      (2:ℝ)^m.primeFactors.card * (∏ p ∈ A, part x p) ≤ 8*allowance x m := by
  obtain ⟨j,hj,A,ha,hc,h0,hs,hu⟩ := choose_three hx m
  refine ⟨A,ha,hc,?_⟩
  have he : (∏ p ∈ A, min 1 (Real.log p / band x j)) =
      ∏ p ∈ m.primeFactors, min 1 (Real.log p / band x j) := by
    apply prod_subset ha
    intro p hp h
    exact min_eq_left ((one_le_div (band_pos hx j)).mpr
      (le_of_not_ge (fun hv => h (hs (mem_filter.mpr ⟨hp,hv⟩)))))
  have h1 := prod_le_prod (fun p _ => part_nn x p)
    (fun p (h : p ∈ A) => piece_part hx (hu p h))
  rw [prod_mul_distrib,prod_const,he] at h1
  have h2 : (2/(2:ℝ)^j)^A.card ≤ 8*(1/8:ℝ)^j := by
    rcases h0 with rfl|he
    · norm_num
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans (by norm_num)
    rw [he,div_pow,←pow_mul,mul_comm j 3,pow_mul,div_pow]
    norm_num [div_eq_mul_inv]
  have hn : 0 ≤ ∏ p ∈ m.primeFactors, min 1 (Real.log p / band x j) :=
    prod_nonneg fun p _ => le_min zero_le_one (div_nonneg
      (Real.log_natCast_nonneg _) (band_pos hx j).le)
  refine le_trans (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right h2 hn)) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (allowance_ge hj m) (by norm_num : (0:ℝ) ≤ 8))
  simp only [feeAt,W,slope,prod_mul_distrib,prod_const]
  exact le_of_eq (by ring)
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)

/-- Möbius inversion of the kth positive-part power in units of log x. -/

def curve (x m k : ℕ) (t : ℝ) :=
  ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - part x d) 0)^k

lemma curve_cont (x m k : ℕ) : Continuous (curve x m k) := by
  unfold curve
  fun_prop

lemma curve_one (x k : ℕ) (t : ℝ) : curve x 1 k t = (max t 0)^k := by
  simp [curve,part]

lemma curve_linear (hx : 0 < Real.log x) (m : ℕ) (t : ℝ) :
    curve x m 1 t = cut m (t*Real.log x) / Real.log x := by
  rw [curve,cut,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [pow_one,mul_div_assoc,←max_div_div_right hx.le,sub_div,
    mul_div_cancel_right₀ _ hx.ne',zero_div,part]

lemma curve_M (hx : 0 < Real.log x) (m k : ℕ) (t : ℝ) :
    curve x m k t =
      TwinSmooth.M m (fun u => max (u/Real.log x) 0 ^ k) (t*Real.log x) := by
  unfold curve TwinSmooth.M
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  rw [sub_div,mul_div_cancel_right₀ _ hx.ne',part]

lemma curve_rad (hx : 0 < Real.log x) (hm : 0 < m) (k : ℕ) (t : ℝ) :
    curve x m k t = curve x (value m.primeFactors) k t := by
  rw [curve_M hx,curve_M hx,M_rad hm]

lemma curve_insert (hx : 0 < Real.log x) (ha : Primes (insert p A)) (hp : p ∉ A)
    (k : ℕ) (t : ℝ) :
    curve x (value (insert p A)) k t =
    curve x (value A) k t - curve x (value A) k (t-part x p) := by
  rw [curve_M hx,curve_M hx,curve_M hx,M_insert ha hp,sub_mul,part,
    div_mul_cancel₀ _ hx.ne']

lemma primitive (hk : 0 < k) (t : ℝ) :
    (∫ y in (0:ℝ)..t, max y 0 ^ k) = (max t 0)^(k+1)/(k+1:ℝ) := by
  rcases le_total 0 t with ht|ht
  · have h : Set.EqOn (fun y : ℝ => max y 0 ^k) (fun y => y^k) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      intro y hy
      exact congrArg (·^k) (max_eq_left hy.1)
    rw [intervalIntegral.integral_congr h,integral_pow,max_eq_left ht]
    simp
  have h : Set.EqOn (fun y : ℝ => max y 0 ^ k) (fun _ => 0) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_ge ht]
    intro y hy
    simp [max_eq_right hy.2,zero_pow hk.ne']
  rw [intervalIntegral.integral_congr h,max_eq_right ht]
  simp

lemma between (hk : 0 < k) (s t : ℝ) :
    (∫ y in s..t, max y 0 ^k) = ((max t 0)^(k+1)-(max s 0)^(k+1))/(k+1:ℝ) := by
  have hc : Continuous (fun y : ℝ => max y 0 ^k) :=
    (continuous_id.max continuous_const).pow k
  have h := intervalIntegral.integral_add_adjacent_intervals («μ» := volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
  rw [primitive hk,primitive hk] at h
  rw [sub_div]
  exact eq_sub_of_add_eq' h

theorem curve_diff (hk : 0 < k) (x m : ℕ) (s t : ℝ) :
    curve x m (k+1) t - curve x m (k+1) s =
      (k+1:ℝ) * ∫ y in s..t, curve x m k y := by
  unfold curve
  rw [intervalIntegral.integral_finsetSum
    (f:=fun d y => (μ d:ℝ)*max (y-part x d) 0 ^k)
    (fun d _ => (continuous_const.mul ((TwinQuadratic.ramp_cont _).pow k)).intervalIntegrable _ _),
    mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ => max y 0 ^k) (part x d),
    between hk,mul_left_comm,mul_div_cancel₀ _ (by positivity),mul_sub]

lemma curve_zero (hk : 0 < k) (x m : ℕ) : curve x m k 0 = 0 := by
  refine sum_eq_zero fun p hp => ?_
  rw [max_eq_right (sub_nonpos.mpr (part_nn x p)),zero_pow hk.ne',mul_zero]

lemma curve_next (hk : 0 < k) (x m : ℕ) (t : ℝ) :
    curve x m (k+1) t = (k+1:ℝ) * ∫ y in (0:ℝ)..t, curve x m k y := by
  simpa only [curve_zero (Nat.succ_pos k),sub_zero] using curve_diff hk x m 0 t
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)

lemma sum_paid (ha : Primes A) {F : ℕ → ℝ}
    (h : ∀ d ∈ (value A).divisors, |F d| ≤ C) :
    |∑ d ∈ (value A).divisors, F d| ≤ (2:ℝ)^A.card * C := by
  have hs : Squarefree (value A) := TwinUpper.squarefree_prod_primes ha
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C h).trans_eq ?_)
  rw [nsmul_eq_mul,TwinCenter.sf_card hs,TwinPower.factors ha]
  push_cast
  rfl

lemma crude (ha : Primes A) (x k : ℕ) (ht : t ≤ 2) :
    |curve x (value A) k t| ≤ (2:ℝ)^A.card * 3^k := by
  refine sum_paid ha fun d _ => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg (le_max_right (t-part x d) 0) k)]
  refine (mul_le_of_le_one_left (pow_nonneg (le_max_right _ _) _) (TwinCenter.abs_mu_le d)).trans ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le
    ((sub_le_self _ (part_nn _ _)).trans (by linarith)) (by norm_num)) _

lemma first_lip (ha : Primes A) (x : ℕ) (s t : ℝ) :
    |curve x (value A) 1 t - curve x (value A) 1 s| ≤ (2:ℝ)^A.card * |t-s| := by
  rw [curve,curve,←sum_sub_distrib]
  refine sum_paid ha fun d _ => ?_
  rw [pow_one,pow_one,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (TwinCenter.abs_mu_le d)).trans ?_
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by ring_nf)

lemma one_point (hx : 0 < Real.log x) (ha : Primes A) (hp : p ∈ A) (t : ℝ) :
    |curve x (value A) 1 t| ≤ (2:ℝ)^(A.erase p).card * part x p := by
  have h := curve_insert hx (A:=A.erase p) (p:=p) (by rwa [insert_erase hp])
    (notMem_erase _ _) 1 t
  rw [insert_erase hp] at h
  rw [h]
  simpa only [sub_sub_cancel,abs_of_nonneg (part_nn x p)] using
    first_lip (A:=A.erase p) (fun _ h => ha _ (mem_erase.mp h).2) x (t-part x p) t

lemma curve_step (hx : 0 < Real.log x) (ha : Primes A) (hp : p ∈ A)
    (hk : 0 < k) (t : ℝ) :
    curve x (value A) (k+1) t =
      (k+1:ℝ) * ∫ u in (t-part x p)..t, curve x (value (A.erase p)) k u := by
  have h := curve_insert hx (A:=A.erase p) (p:=p) (by rwa [insert_erase hp])
    (notMem_erase _ _) (k+1) t
  rw [insert_erase hp] at h
  rw [h,curve_diff hk]

lemma marked (hx : 0 < Real.log x) (ha : Primes A) (hb : B ⊆ A)
    (hk : 0 < k) (hu : k ≤ 3) (hh : B.card ≤ k) (ht : t ≤ 2) :
    |curve x (value A) k t| ≤ (2:ℝ)^A.card * 3^k * (∏ p ∈ B, part x p) := by
  induction k generalizing A B t with
  | zero => omega
  | succ k ih =>
    rcases B.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · rw [prod_empty,mul_one]
      exact crude ha x _ ht
    have hp' := hb hp
    have hA : Primes (A.erase p) := fun _ h => ha _ (mem_erase.mp h).2
    have hB : B.erase p ⊆ A.erase p := erase_subset_erase _ hb
    have hn : (B.erase p).card ≤ k := by rw [card_erase_of_mem hp];omega
    rw [←mul_prod_erase _ _ hp,←card_erase_add_one hp',pow_succ (2:ℝ),pow_succ (3:ℝ)]
    have hc := prod_nonneg (s:=B.erase p) fun q _ => part_nn x q
    have hl := part_nn x p
    rcases k with _|k
    · have hz := card_eq_zero.mp (show (B.erase p).card = 0 by omega)
      rw [hz,prod_empty,pow_zero]
      exact (one_point hx ha hp' t).trans (by
        have := mul_nonneg (show 0 ≤ (2:ℝ)^(A.erase p).card by positivity) hl
        linarith)
    rw [curve_step hx ha hp' (Nat.succ_pos _),abs_mul,abs_of_nonneg (by positivity :
      (0:ℝ) ≤ ((k+1:ℕ):ℝ)+1)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=curve x (value (A.erase p)) (k+1)) (a:=t-part x p) (b:=t)
      (C:=(2:ℝ)^(A.erase p).card * 3^(k+1) * ∏ q ∈ B.erase p, part x q)
      (by
        intro u h
        rw [Set.uIoc_of_le (sub_le_self t hl)] at h
        rw [Real.norm_eq_abs]
        exact ih hA hB (Nat.succ_pos _) (by omega) hn (h.2.trans ht))
    rw [Real.norm_eq_abs,sub_sub_cancel,abs_of_nonneg hl] at hi
    have h3 : ((k+1:ℕ):ℝ)+1 ≤ 6 := by exact_mod_cast (show k+1+1 ≤ 6 by omega)
    exact (mul_le_mul h3 hi (abs_nonneg _) (by norm_num)).trans_eq (by ring)

def price (x m : ℕ) := 216 * allowance x m

lemma price_nn (x m : ℕ) : 0 ≤ price x m :=
  mul_nonneg (by norm_num) (allowance_nn ..)

theorem cubic_bound (hx : 0 < Real.log x) (hm : 0 < m) (ht : t ≤ 2) :
    |curve x m 3 t| ≤ price x m := by
  obtain ⟨A,ha,hc,h⟩ := charge_three hx m
  rw [curve_rad hx hm]
  refine (marked hx (prime_set m) ha (by decide) le_rfl hc ht).trans ?_
  unfold price
  linarith only [h]
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)

lemma part_insert (ha : Primes (insert p A)) (hp : p ∉ A) (x : ℕ) :
    part x (value (insert p A)) = part x p + part x (value A) := by
  have h := value_pos ha.tail
  have h1 := ha.first.pos
  rw [show value (insert p A) = p * value A from prod_insert hp]
  unfold part
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

lemma flat (hx : 0 < Real.log x) (hm : 1 < m) (hs : part x m ≤ s) (ht : part x m ≤ t) :
    curve x m 1 s = curve x m 1 t := by
  rw [curve_linear hx,curve_linear hx,TwinPlateau.cut_flat hm
    ((div_le_iff₀ hx).mp hs) ((div_le_iff₀ hx).mp ht)]

lemma beyond (hx : 0 < Real.log x) (ha : Primes A) (hk : 0 < k)
    (hc : k < A.card) (ht : part x (value A) ≤ t) :
    curve x (value A) k t = 0 := by
  induction A using Finset.induction_on generalizing k t with
  | empty => simp at hc
  | @insert p A hp ih =>
    rw [card_insert_of_notMem hp] at hc
    rw [part_insert ha hp] at ht
    have hn := part_nn x p
    have hu : part x (value A) ≤ t - part x p := by linarith
    have hh : part x (value A) ≤ t := by linarith
    rw [curve_insert hx ha hp]
    rcases k with _|_ | k
    · omega
    · obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < A.card)
      have hv : 1 < value A := (ha.tail q hq).one_lt.trans_le
        (Nat.le_of_dvd (value_pos ha.tail) (dvd_prod_of_mem (fun r => r) hq))
      exact sub_eq_zero.mpr (flat hx hv hh hu)
    rw [curve_diff (Nat.succ_pos k)]
    have hz : Set.EqOn (curve x (value A) (k+1)) (fun _ => 0) (Set.uIcc (t-part x p) t) := by
      rw [Set.uIcc_of_le (sub_le_self _ hn)]
      exact fun u h => ih ha.tail (Nat.succ_pos k) (by omega) (hu.trans h.1)
    rw [intervalIntegral.integral_congr hz]
    simp

lemma shape (hx : 0 < Real.log x) (ha : Primes A) (hk : 0 < k) (hc : A.card ≤ k)
    (t : ℝ) : 0 ≤ curve x (value A) k t ∧ curve x (value A) k t ≤ max t 0 ^ k := by
  induction A using Finset.induction_on generalizing k t with
  | empty =>
    rw [show value ∅ = 1 by simp [value],curve_one]
    exact ⟨pow_nonneg (le_max_right _ _) _,le_rfl⟩
  | @insert p A hp ih =>
    rw [card_insert_of_notMem hp] at hc
    rw [curve_insert hx ha hp]
    have hc' : A.card ≤ k := by omega
    have h := ih ha.tail hk hc' t
    have h' := ih ha.tail hk hc' (t-part x p)
    refine ⟨?_,(sub_le_self _ h'.1).trans h.2⟩
    have hn := part_nn x p
    rcases k with _|_ | k
    · omega
    · have he : A = ∅ := card_eq_zero.mp (by omega)
      rw [he,show value ∅ = 1 by simp [value],curve_one,curve_one,pow_one,pow_one]
      exact sub_nonneg.mpr (max_le_max (sub_le_self t hn) le_rfl)
    rw [curve_diff (Nat.succ_pos k)]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (sub_le_self t hn)
      (fun u _ => (ih ha.tail (Nat.succ_pos k) (by omega) u).1))

/-- Generalized von Mangoldt function divided by the kth power of log x. -/

def high (k x m : ℕ) := curve x m k (part x m)

lemma part_rad (hm : 0 < m) (x : ℕ) :
    part x (value m.primeFactors) ≤ part x m :=
  div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (value_pos (prime_set m)))
    (Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))))
    (Real.log_natCast_nonneg _)

theorem high_zero (hx : 0 < Real.log x) (hm : 0 < m) (hk : 0 < k)
    (hc : k < m.primeFactors.card) : high k x m = 0 := by
  rw [high,curve_rad hx hm]
  exact beyond hx (prime_set m) hk hc (part_rad hm x)

theorem high_range (hx : 0 < Real.log x) (hm : 0 < m) (hk : 0 < k) :
    0 ≤ high k x m ∧ high k x m ≤ (part x m)^k := by
  rcases le_or_gt m.primeFactors.card k with hc|hc
  · rw [high,curve_rad hx hm]
    simpa only [max_eq_left (part_nn x m)] using shape hx (prime_set m) hk hc (part x m)
  rw [high_zero hx hm hk hc]
  exact ⟨le_rfl,pow_nonneg (part_nn x m) _⟩
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)

def mangoldt (k m : ℕ) := ∑ d ∈ m.divisors, (μ d:ℝ) * Real.log (m/d:ℕ)^k

lemma part_sub (hx : 0 < Real.log x) (hd : d ∈ m.divisors) :
    max (part x m - part x d) 0 = Real.log (m/d:ℕ)/Real.log x := by
  obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
  have hm0 := Nat.pos_of_ne_zero hm
  have hd0 := Nat.pos_of_dvd_of_pos hd hm0
  have hc : Real.log d ≤ Real.log m :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hm0 hd))
  rw [part,part,←sub_div,max_eq_left (div_nonneg (sub_nonneg.mpr hc) hx.le),
    Nat.cast_div hd (by positivity : (d:ℝ) ≠ 0),Real.log_div (by positivity) (by positivity)]

theorem high_eq (hx : 0 < Real.log x) (m k : ℕ) :
    high k x m = mangoldt k m / Real.log x^k := by
  rw [high,curve,mangoldt,sum_div]
  exact sum_congr rfl fun d hd => by rw [part_sub hx hd,div_pow,mul_div_assoc]

theorem mangoldt_nn (m : ℕ) (hk : 0 < k) :
    0 ≤ mangoldt k m ∧ mangoldt k m ≤ Real.log m^k := by
  rcases eq_zero_or_pos m with rfl|hm
  · simp [mangoldt]
  have hx : 0 < Real.log (2:ℕ) := Real.log_pos (by norm_num)
  have h := high_range hx hm hk
  rw [high_eq hx,part,div_pow,div_le_div_iff_of_pos_right (by positivity)] at h
  have ht := (le_div_iff₀ (pow_pos hx k)).mp h.1
  rw [zero_mul] at ht
  exact ⟨ht,h.2⟩

def indicator (k x : ℕ) :=
  (Real.log x)^2/(x:ℝ) * ∑ n ∈ TwinDual.composites x, high k x n * high k x (n+2)

/-- A positive weighted count on a restricted set of pairs. -/

def cases (k x : ℕ) :=
  (TwinDual.composites x).filter fun n =>
    n.primeFactors.card ≤ k ∧ (n+2).primeFactors.card ≤ k

theorem restricted (hx : 0 < Real.log x) (hk : 0 < k) :
    indicator k x = (Real.log x)^2/x *
      ∑ n ∈ cases k x, high k x n * high k x (n+2) := by
  rw [indicator,cases,sum_filter]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have h0 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
  split_ifs with h
  · rfl
  by_cases ha : n.primeFactors.card ≤ k
  · have hb := mt (fun hb => And.intro ha hb) h
    rw [high_zero hx (by omega : 0 < n+2) hk (lt_of_not_ge hb),mul_zero]
  rw [high_zero hx (by omega : 0 < n) hk (lt_of_not_ge ha),zero_mul]
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}

/-- Iterating integration from order three, without the normalization
by a factorial in the result. -/

def lift (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F
  | k+1 => fun t => (k+4:ℝ) * ∫ y in (0:ℝ)..t, lift F k y

lemma lift_cont (hf : Continuous F) (k : ℕ) : Continuous (lift F k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [lift]
    exact continuous_const.mul (intervalIntegral.continuous_primitive
      (fun _ _ => ih.intervalIntegrable _ _) _)

lemma lift_sub (hf : Continuous F) (hg : Continuous G) (k : ℕ) (t : ℝ) :
    lift (fun u => F u - G u) k t = lift F k t - lift G k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [lift,lift,lift]
    simp_rw [ih]
    rw [intervalIntegral.integral_sub ((lift_cont hf k).intervalIntegrable _ _)
      ((lift_cont hg k).intervalIntegrable _ _),mul_sub]

lemma lift_zero (h : ∀ u ∈ Set.Icc 0 s, F u = 0) (k : ℕ) (ht : t ∈ Set.Icc 0 s) :
    lift F k t = 0 := by
  induction k generalizing t with
  | zero => exact h _ ht
  | succ k ih =>
    have he : Set.EqOn (lift F k) (fun _ => 0) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      exact fun u hu => ih ⟨hu.1,hu.2.trans ht.2⟩
    simp only [lift]
    rw [intervalIntegral.integral_congr he]
    simp

lemma lift_step (hf : Continuous F) (h : ∀ u ∈ Set.Icc 0 s, F u = 0) (hs : 0 ≤ s)
    (k : ℕ) (t : ℝ) :
    lift F (k+1) t = (k+4:ℝ) * ∫ y in s..t, lift F k y := by
  have hc := lift_cont hf k
  have h0 : Set.EqOn (lift F k) (fun _ => 0) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs]
    exact fun _ hq => lift_zero h k hq
  simp only [lift]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)]
  conv_lhs =>
    rw [intervalIntegral.integral_congr h0]
  simp

def growth (k : ℕ) := (k+1:ℝ)^3

lemma growth_pos (k : ℕ) : 0 < growth k := by unfold growth;positivity

lemma growth_step (k : ℕ) : (k+4:ℝ) * growth k / (k+1:ℝ) ≤ growth (k+1) := by
  rw [div_le_iff₀ (by positivity),growth,growth]
  push_cast
  linarith [show 0 ≤ (3*(k:ℝ)+4)*(k+1) by positivity]

lemma lift_gap (hf : Continuous F) (h : ∀ u ∈ Set.Icc 0 s, F u = 0)
    (hs : 0 ≤ s) (ht : s ≤ t) (hb : ∀ u ∈ Set.Icc s t, |F u| ≤ C) (k : ℕ) :
    |lift F k t| ≤ growth k * C * (t-s)^k := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb s ⟨le_rfl,ht⟩)
  induction k generalizing t with
  | zero =>
    simpa [lift,growth] using hb t ⟨ht,le_rfl⟩
  | succ k ih =>
    have hg := lift_cont hf k
    have hq : |∫ u in s..t, lift F k u| ≤
        ∫ u in s..t, growth k * C * (u-s)^k := by
      rw [←Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
      refine intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable _ _)
        ((show Continuous (fun u => growth k * C * (u-s)^k) by fun_prop).intervalIntegrable _ _) ?_
      intro u hu
      rw [Real.norm_eq_abs]
      exact ih hu.1 (fun v hv => hb v ⟨hv.1,hv.2.trans hu.2⟩)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun v : ℝ => v^k) s,
      integral_pow,sub_self,zero_pow (Nat.succ_ne_zero k),sub_zero] at hq
    rw [lift_step hf h hs,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+4)]
    refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
    have hx := sub_nonneg.mpr ht
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (growth_step k) hc) (pow_nonneg hx (k+1)))
    ring
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}

def clip (s : ℝ) (F : ℝ → ℝ) (u : ℝ) := F (min u s)

lemma clip_cont (s : ℝ) (hf : Continuous F) : Continuous (clip s F) :=
  hf.comp (continuous_id.min continuous_const)

lemma clip_nn (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ min t s := le_min ht hs

lemma clip_gap (hf : Continuous F) (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : ∀ u ∈ Set.Icc s t, |F u| ≤ C) (k : ℕ) :
    |lift F k t - lift (clip s F) k t| ≤ growth k * (2*C) * (t-s)^k := by
  rw [←lift_sub hf (clip_cont s hf)]
  refine lift_gap (hf.sub (clip_cont _ hf)) ?_ hs ht ?_ k
  · intro u hu
    change F u - F (min u s) = 0
    rw [min_eq_left hu.2,sub_self]
  intro u hu
  change |F u - F (min u s)| ≤ _
  rw [min_eq_right hu.1,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb u hu) (hb s ⟨le_rfl,ht⟩))

lemma lift_bound (hf : Continuous F) (h0 : F 0 = 0) (ht : 0 ≤ t)
    (hb : ∀ u ∈ Set.Icc 0 t, |F u| ≤ C) (k : ℕ) :
    |lift F k t| ≤ growth k * C * t^k := by
  simpa only [sub_zero] using lift_gap hf
    (show ∀ u ∈ Set.Icc (0:ℝ) 0, F u = 0 by simpa using h0) le_rfl ht hb k

lemma clip_unit (hf : Continuous F) (h0 : F 0 = 0) (hs : 0 ≤ s)
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, |F u| ≤ C) (k : ℕ) :
    |lift (clip s F) k 1| ≤ growth k * C := by
  have h1 : clip s F 0 = 0 := by rw [clip,min_eq_left hs,h0]
  have h2 : ∀ u ∈ Set.Icc (0:ℝ) 1, |clip s F u| ≤ C := fun u hu =>
    hb _ ⟨clip_nn hs hu.1,(min_le_left u s).trans hu.2⟩
  simpa only [one_pow,mul_one] using lift_bound (clip_cont s hf) h1 zero_le_one h2 k

def speed (k : ℕ) := (k+4:ℝ)*growth k*2^k

lemma speed_pos (k : ℕ) : 0 < speed k := by
  have := growth_pos k
  unfold speed
  positivity

lemma near_one (hf : Continuous F) (h0 : F 0 = 0) (ht : 1 ≤ t) (hu : t ≤ 2)
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 2, |F u| ≤ C) (k : ℕ) :
    |lift F (k+1) t - lift F (k+1) 1| ≤ speed k * (t-1) * C := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0 ⟨le_rfl,by norm_num⟩)
  have hg := lift_cont hf k
  have hj : |∫ v in (1:ℝ)..t, lift F k v| ≤ growth k * C * 2^k * (t-1) := by
    have hv := intervalIntegral.norm_integral_le_of_norm_le_const (f:=lift F k)
      (a:=1) (b:=t) (C:=growth k*C*2^k) (by
        intro u huu
        rw [Set.uIoc_of_le ht] at huu
        have hq := (zero_lt_one.trans huu.1).le
        have hr := huu.2.trans hu
        rw [Real.norm_eq_abs]
        exact (lift_bound hf h0 hq (fun v h => hb v ⟨h.1,h.2.trans hr⟩) k).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hr k) (mul_nonneg (growth_pos _).le hc)))
    rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)] at hv
  simp only [lift]
  rw [←mul_sub,←intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 1 t),add_sub_cancel_left,
    abs_mul,abs_of_pos (by positivity : (0:ℝ) < k+4)]
  exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq (by unfold speed;ring)

lemma clip_near (hf : Continuous F) (h0 : F 0 = 0) (hs : 0 ≤ s) (hs' : s < 1)
    (ht : 1 ≤ t) (hu : t ≤ 2) (hb : ∀ u ∈ Set.Icc (0:ℝ) 2, |F u| ≤ C)
    (he : speed k * (t-1) ≤ growth (k+1) * (1-s)^(k+1)) :
    |lift F (k+1) t - lift (clip s F) (k+1) 1| ≤
      3 * growth (k+1) * (1-s)^(k+1) * C := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0 ⟨le_rfl,by norm_num⟩)
  have hu := (near_one hf h0 ht hu hb k).trans (mul_le_mul_of_nonneg_right he hc)
  have hv := clip_gap hf hs hs'.le (fun u h => hb u
    ⟨hs.trans h.1,h.2.trans (by norm_num)⟩) (k+1)
  exact (abs_sub_le _ (lift F (k+1) 1) _).trans ((add_le_add hu hv).trans_eq (by ring))
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}

lemma compare_mul {u v w z C D E F : ℝ} (hu : |u| ≤ C) (hz : |z| ≤ D)
    (h1 : |u-w| ≤ E) (h2 : |v-z| ≤ F) :
    |u*v-w*z| ≤ C*F + E*D := by
  rw [show u*v-w*z = u*(v-z) + (u-w)*z by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add
    (mul_le_mul hu h2 (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul h1 hz (abs_nonneg _) ((abs_nonneg _).trans h1))

def err (s : ℝ) (k : ℕ) := growth k ^ 2 * (1-s)^k

lemma err_nn (hs : s ≤ 1) (k : ℕ) : 0 ≤ err s k :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hs) _)
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (odds composites)

/-- Order k+3, with the third-order function kept constant after s. -/

def short (s : ℝ) (k x m : ℕ) := lift (clip s (curve x m 3)) k 1

lemma full_lift (x m k : ℕ) (t : ℝ) :
    curve x m (k+3) t = lift (curve x m 3) k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+3 = k+3+1 by omega,curve_next (by omega : 0 < k+3)]
    simp_rw [ih]
    simp only [lift]
    push_cast
    ring

lemma short_bound (hs : 0 ≤ s) (hx : 0 < Real.log x) (hm : 0 < m) (k : ℕ) :
    |short s k x m| ≤ growth k * price x m :=
  clip_unit (curve_cont ..) (curve_zero (by decide : 0 < 3) x m) hs
    (fun _ h => cubic_bound hx hm (h.2.trans (by norm_num))) k

lemma near_point (hs : s < 1) (_hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, ∀ m : ℕ, x < m → m ≤ 3*x →
    1 ≤ part x m ∧ part x m ≤ 2 ∧
    speed (k-1) * (part x m - 1) ≤ growth k * (1-s)^k := by
  have ha := growth_pos k
  have hb := sub_pos.mpr hs
  have hu : 0 < growth k * (1-s)^k := by positivity
  have hv := (tendsto_const_nhds (x:=(2:ℝ)*speed (k-1))).div_atTop log_nat
  filter_upwards [hv.eventually_le_const hu,log_nat.eventually_ge_atTop 2,
    eventually_gt_atTop 0] with x h hl hx m hm hu'
  have h1 : Real.log x ≤ Real.log m :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hm.le)
  have h2 : Real.log m ≤ Real.log x + 2 :=
    (Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
      (Nat.cast_le.mpr hu')).trans (TwinCenter.log_3x hx)
  have hl' : 0 < Real.log x := by linarith
  refine ⟨(one_le_div hl').mpr h1,(div_le_iff₀ hl').mpr (by linarith),?_⟩
  have ha' : part x m - 1 ≤ 2/Real.log x := by
    rw [sub_le_iff_le_add,part,div_le_iff₀ hl',add_mul,div_mul_cancel₀ _ hl'.ne']
    linarith
  refine (mul_le_mul_of_nonneg_left ha' (speed_pos _).le).trans ?_
  rw [←mul_div_assoc,mul_comm _ (2:ℝ)]
  exact h

lemma price_bounds (hs : 0 ≤ s) (hs' : s < 1) (hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, ∀ m : ℕ, x < m → m ≤ 3*x →
    |short s k x m| ≤ growth k * price x m ∧
    |high (k+3) x m - short s k x m| ≤ 3 * growth k * (1-s)^k * price x m ∧
    |high (k+3) x m| ≤ 4 * growth k * price x m := by
  rcases k with _|k
  · omega
  filter_upwards [near_point hs' hk,log_nat.eventually_gt_atTop 0] with x h hx m hm hu
  obtain ⟨h1,h2,h3⟩ := h m hm hu
  have hp : 0 < m := by omega
  have hd := short_bound hs hx hp (k+1)
  have he : |high (k+1+3) x m - short s (k+1) x m| ≤
      3 * growth (k+1) * (1-s)^(k+1) * price x m := by
    rw [high,full_lift,short]
    exact clip_near (curve_cont ..) (curve_zero (by decide : 0 < 3) x m) hs hs'
      h1 h2 (fun _ hy => cubic_bound hx hp hy.2) h3
  refine ⟨hd,he,?_⟩
  have ha := price_nn x m
  have hb := growth_pos (k+1)
  have hn := pow_le_one₀ (sub_nonneg.mpr hs'.le) (sub_le_self 1 hs) (n:=k+1)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity :
    0 ≤ 3 * growth (k+1))) ha
  have hf := abs_sub_le (high (k+1+3) x m) (short s (k+1) x m) 0
  rw [sub_zero,sub_zero] at hf
  exact hf.trans ((add_le_add (he.trans hh) hd).trans_eq (by ring))
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (odds composites)

lemma point_error (hs : 0 ≤ s) (hs' : s < 1) (hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, ∀ n ∈ odds x,
      |high (k+3) x n * high (k+3) x (n+2) - short s k x n * short s k x (n+2)| ≤
        15 * err s k * (price x n * price x (n+2)) := by
  filter_upwards [price_bounds hs hs' hk,eventually_ge_atTop 2] with x h hx n hn
  have hv := mem_Ioc.mp (mem_filter.mp hn).1
  obtain ⟨_,h1,h2⟩ := h n hv.1 (by omega)
  obtain ⟨h3,h4,_⟩ := h (n+2) (by omega) (by omega)
  exact (compare_mul h2 h3 h1 h4).trans_eq (by unfold err;ring)

def proxy (s : ℝ) (k x : ℕ) :=
  (Real.log x)^2/x * ∑ n ∈ composites x, short s k x n * short s k x (n+2)

def charge := 15 * 216^2 * jointC

lemma price_pair (hx : 100 ≤ Real.log x) :
    ∑ n ∈ composites x, price x n * price x (n+2) ≤
      216^2 * (jointC*x/(Real.log x)^2) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ => mul_nonneg (price_nn _ _) (price_nn _ _))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (joint_allowance hx)
    (by norm_num : (0:ℝ) ≤ 216^2))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun n _ => by unfold price;ring)

/-- Removing all divisor terms beyond the chosen fixed level costs an
exponentially decreasing error in the order. -/

theorem replace (hs : 0 ≤ s) (hs' : s < 1) (hk : 0 < k) :
    ∀ᶠ x : ℕ in atTop, |indicator (k+3) x - proxy s k x| ≤ charge * err s k := by
  filter_upwards [point_error hs hs' hk,log_nat.eventually_ge_atTop 100,eventually_gt_atTop 0]
    with x h hx hx'
  rw [indicator,proxy,←mul_sub,abs_mul,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (Real.log x)^2/x),←sum_sub_distrib]
  have hu := err_nn hs'.le k
  have hp : 0 < Real.log x := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => h n (mem_filter.mp hn).1))
    (by positivity : 0 ≤ (Real.log x)^2/x)) ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price_pair hx) (by positivity)) (by positivity)).trans_eq ?_
  unfold charge
  field_simp
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (odds composites)

lemma third_limit : Tendsto (fun k : ℕ => err (1/3) k) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 6
    (by norm_num : |(1-1/3:ℝ)| < 1)).comp (tendsto_add_atTop_nat 1)
  have he := h.const_mul (3/2)
  rw [mul_zero] at he
  refine he.congr fun k => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,err,growth]
  ring

lemma short_lower (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
      indicator (k+3) x ≤ proxy (1/3) k x + ε := by
  have he := third_limit.const_mul charge
  rw [mul_zero] at he
  filter_upwards [he.eventually_le_const hε,eventually_gt_atTop 0] with k hk hk'
  filter_upwards [replace (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) hk'] with x hx
  exact sub_le_iff_le_add'.mp ((abs_le.mp hx).2.trans hk)
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (odds composites)

lemma lift_rec (k : ℕ) (F : ℝ → ℝ) : lift F k =
    Nat.rec (motive:=fun _ => ℝ → ℝ) F
      (fun i G t => (i+4:ℝ) * ∫ u in (0:ℝ)..t, G u) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lift,ih]

lemma short_public (k x : ℕ) : proxy (1/3) k x =
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let J := fun m : ℕ => Nat.rec (motive:=fun _ => ℝ → ℝ)
      (fun t : ℝ => ∑ d ∈ m.divisors,
        (μ d:ℝ) * (max (min t (1/3) - Real.log d/L) 0)^3)
      (fun i F t => (i+4:ℝ) * ∫ u in (0:ℝ)..t, F u) k 1
    L^2 / (x:ℝ) * (∑ n ∈ E, J n * J (n+2)) := by
  unfold proxy short
  simp_rw [lift_rec]
  rfl

lemma high_public (k : ℕ) (hl : 0 < Real.log x) : indicator (k+3) x =
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let W := fun m : ℕ =>
      (∑ d ∈ m.divisors, (μ d:ℝ) * Real.log (m/d:ℕ)^(k+3)) / L^(k+3)
    let G := E.filter fun n => n.primeFactors.card ≤ k+3 ∧ (n+2).primeFactors.card ≤ k+3
    L^2 / (x:ℝ) * (∑ n ∈ G, |W n * W (n+2)|) := by
  rw [restricted hl (by omega : 0 < k+3)]
  have h : ∀ n : ℕ, 0 ≤ mangoldt (k+3) n / Real.log x^(k+3) := fun n =>
    div_nonneg (mangoldt_nn n (by omega : 0 < k+3)).1 (by positivity)
  simp_rw [high_eq hl]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  exact (abs_of_nonneg (mul_nonneg (h n) (h (n+2)))).symm
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinSmooth (Primes M_rad M_insert prime_set)
open TwinNair (value value_pos)
open TwinCenter (cut)
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (odds composites)

theorem third_step : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2.H3 := by
  intro ε he
  filter_upwards [short_lower he] with k hk
  filter_upwards [hk,log_nat.eventually_gt_atTop 0] with x hx hl
  rw [high_public k hl,short_public] at hx
  exact hx
end
end TwinHigh
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2.H3 := TwinHigh.third_step
