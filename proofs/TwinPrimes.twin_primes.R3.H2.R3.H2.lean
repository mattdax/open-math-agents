import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3
import Mathlib

-- Credit: @mattdax

/-
# Small factors and the exact quadratic center

The average of the quadratic cutoff is a difference of cubic
cutoffs. A cosine series and a uniform upper bound for multiplicative
weights on shifted primes control the terms with small factors.
When all factors exceed x^(u²), the total of 2^ω is O_u(x/log² x).
This gives an elementary absolute error estimate for changing to
the exact center. A square-divisor bound handles repeated factors.
The same multiplicative estimate on tenth-root candidates supplies
the positive constant in the comparison.

The elementary Mertens argument uses parts of mse-511808 assembled by
@deetilya, in particular work of @Oceanswave.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.lean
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
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
open Finset Real Filter
open scoped ArithmeticFunction

namespace M511

lemma ev (r c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ x : ℕ in Filter.atTop, Real.log (x : ℝ) ^ r ≤ c * (x : ℝ) ^ s := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop r hs).def hc).natCast_atTop] with x hx
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg x) r),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) s)] at hx
end M511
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
open Filter Finset M511
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_nat : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end
end TwinBilinear

namespace TwinBilinear
open Filter Finset M511
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def window (x : ℕ) : Finset ℕ := (Ioc x (2*x)).filter Nat.Prime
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

lemma linear_block {d q a : ℕ} (hd : 1 ≤ d) (hq : 0 < q) :
    ((Finset.Icc (a * q + 1) (a * q + q)).filter (fun m => q ∣ poly d m)).card =
      ((Finset.range q).filter (fun x => q ∣ poly d x)).card := by
  refine Finset.card_bij (fun m _ => m % q) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt m hq, ?_⟩
    have hcongr : m ≡ m % q [MOD q] := (Nat.mod_modEq m q).symm
    exact (poly_congr hd hcongr).mp hm.2
  · intro m₁ hm₁ m₂ hm₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have hm1_mod : m₁ % q = (m₁ - a * q) % q := by
      have h1 : m₁ = (m₁ - a * q) + a * q := by omega
      conv_lhs => rw [h1, Nat.add_mul_mod_self_right]
    have hm2_mod : m₂ % q = (m₂ - a * q) % q := by
      have h2 : m₂ = (m₂ - a * q) + a * q := by omega
      conv_lhs => rw [h2, Nat.add_mul_mod_self_right]
    have hmod' : (m₁ - a * q) % q = (m₂ - a * q) % q := by rw [← hm1_mod, ← hm2_mod, hmod]
    have hsub_eq : m₁ - a * q = m₂ - a * q := by
      have h1_le : m₁ - a * q ≤ q := by omega
      have h2_le : m₂ - a * q ≤ q := by omega
      have h1_pos : 0 < m₁ - a * q := by omega
      have h2_pos : 0 < m₂ - a * q := by omega
      rcases h1_le.eq_or_lt with h1q | h1q <;> rcases h2_le.eq_or_lt with h2q | h2q
      · omega
      · rw [h1q, Nat.mod_self, Nat.mod_eq_of_lt h2q] at hmod'; omega
      · rw [h2q, Nat.mod_self, Nat.mod_eq_of_lt h1q] at hmod'; omega
      · rw [Nat.mod_eq_of_lt h1q, Nat.mod_eq_of_lt h2q] at hmod'; exact hmod'
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    by_cases hy0 : y = 0
    · refine ⟨a * q + q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have h1 : q ∣ a * q + q := ⟨a + 1, by ring⟩
        unfold poly
        split
        next h => rw [← h]; exact dvd_mul_of_dvd_right h1 _
        exact dvd_mul_of_dvd_left h1 _
      · rw [hy0, show a * q + q = (a + 1) * q by ring, Nat.mul_mod_left]
    · refine ⟨a * q + y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have hcongr : a * q + y ≡ y [MOD q] := by
          rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        exact (poly_congr hd hcongr).mpr hy.2
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hy.1]

lemma linear_error {d q N : ℕ} (hd : 1 ≤ d) (ho : Odd d) (hq : Squarefree q) :
    |(((Finset.Icc 1 N).filter (fun m => q ∣ poly d m)).card : ℝ) - (N : ℝ) * rhoD (2*d) q| ≤
      (gD (2*d) q : ℝ) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  set k := N / q
  set r := N % q
  have hN_eq : N = k * q + r := by rw [mul_comm]; exact (Nat.div_add_mod N q).symm
  have hr_lt : r < q := Nat.mod_lt N hq_pos
  have hpart : Finset.Icc 1 N =
      ((Finset.range k).biUnion (fun a => Finset.Icc (a * q + 1) (a * q + q))) ∪
        Finset.Icc (k * q + 1) (k * q + r) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hm1, hmN⟩
      by_cases hmk : m ≤ k * q
      · left
        refine ⟨(m - 1) / q, ?_, ?_, ?_⟩
        · have hm1_lt : m - 1 < k * q := by omega
          exact (Nat.div_lt_iff_lt_mul hq_pos).mpr hm1_lt
        · have hdm := Nat.div_mul_le_self (m - 1) q
          have hdm' : (m - 1) / q * q ≤ m - 1 := hdm
          omega
        · have hdm := Nat.div_add_mod (m - 1) q
          have hmod_lt : (m - 1) % q < q := Nat.mod_lt (m - 1) hq_pos
          have hdm' : q * ((m - 1) / q) = (m - 1) / q * q := Nat.mul_comm _ _
          omega
      · right; omega
    · rintro (⟨a, hak, hm1, hm2⟩ | ⟨hm1, hm2⟩)
      · refine ⟨by omega, ?_⟩
        have h1 : a + 1 ≤ k := hak
        have h2 : (a + 1) * q ≤ k * q := Nat.mul_le_mul_right q h1
        have h3 : (a + 1) * q = a * q + q := by ring
        omega
      · omega
  have hdisj_rem : Disjoint ((Finset.range k).biUnion (fun a => Finset.Icc (a * q + 1) (a * q + q)))
      (Finset.Icc (k * q + 1) (k * q + r)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc] at hm1 hm2
    rcases hm1 with ⟨a, hak, _, hma⟩
    have h1 : (a + 1) * q ≤ k * q := Nat.mul_le_mul_right q hak
    have h2 : (a + 1) * q = a * q + q := by ring
    omega
  have hdisj_blocks : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      (fun a => Finset.Icc (a * q + 1) (a * q + q)) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (a₁ + 1) * q ≤ a₂ * q := Nat.mul_le_mul_right q hlt
      have h2 : (a₁ + 1) * q = a₁ * q + q := by ring
      omega
    · have h1 : (a₂ + 1) * q ≤ a₁ * q := Nat.mul_le_mul_right q hlt
      have h2 : (a₂ + 1) * q = a₂ * q + q := by ring
      omega
  have hcount_split : ((Finset.Icc 1 N).filter (fun m => q ∣ poly d m)).card =
      k * gD (2*d) q + ((Finset.Icc (k * q + 1) (k * q + r)).filter (fun m => q ∣ poly d m)).card := by
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (disjoint_of_subset_left (Finset.filter_subset _ _)
        (disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_rem))]
    congr 1
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · have hblock : ∀ a ∈ Finset.range k,
          ((Finset.Icc (a * q + 1) (a * q + q)).filter (fun m => q ∣ poly d m)).card =
            gD (2*d) q := fun a _ => by
        rw [linear_block hd hq_pos, linear_classes hd ho hq]
      rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro a₁ ha₁ a₂ ha₂ hne
      exact disjoint_of_subset_left (Finset.filter_subset _ _)
        (disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj_blocks ha₁ ha₂ hne))
  have hrem_le : ((Finset.Icc (k * q + 1) (k * q + r)).filter (fun m => q ∣ poly d m)).card ≤
      gD (2*d) q := by
    rw [← linear_classes hd ho hq]
    refine Finset.card_le_card_of_injOn (fun m => m % q) ?_ ?_
    · intro m hm
      have hm' := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hq_pos), ?_⟩)
      have hcongr : m ≡ m % q [MOD q] := (Nat.mod_modEq m q).symm
      exact (poly_congr hd hcongr).mp hm'.2
    · intro m₁ hm₁ m₂ hm₂ hmod
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).1
      dsimp only at hmod
      have hm1_mod : m₁ % q = m₁ - k * q := by
        have h1' : m₁ = (m₁ - k * q) + k * q := by omega
        conv_lhs => rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hm2_mod : m₂ % q = m₂ - k * q := by
        have h2' : m₂ = (m₂ - k * q) + k * q := by omega
        conv_lhs => rw [h2', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1_mod, hm2_mod] at hmod
      omega
  have hN_rho : (N : ℝ) * rhoD (2*d) q = (k : ℝ) * gD (2*d) q + (r : ℝ) / q * gD (2*d) q := by
    unfold rhoD
    rw [hN_eq]
    push_cast
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    field_simp
  have hrem_nn : (0 : ℝ) ≤ (((Finset.Icc (k * q + 1) (k * q + r)).filter
      (fun m => q ∣ poly d m)).card : ℝ) := Nat.cast_nonneg _
  have hrem_ub : (((Finset.Icc (k * q + 1) (k * q + r)).filter (fun m => q ∣ poly d m)).card : ℝ) ≤
      (gD (2*d) q : ℝ) := by exact_mod_cast hrem_le
  have hr_frac_nn : 0 ≤ (r : ℝ) / q * gD (2*d) q := by positivity
  have hr_frac_ub : (r : ℝ) / q * gD (2*d) q ≤ gD (2*d) q := by
    have : (r : ℝ) / q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr_lt.le)
    calc (r : ℝ) / q * gD (2*d) q ≤ 1 * gD (2*d) q := mul_le_mul_of_nonneg_right this (by positivity)
      _ = gD (2*d) q := one_mul _
  rw [hcount_split]
  push_cast
  rw [hN_rho, abs_le]
  constructor <;> linarith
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
open TwinUpper

lemma log_rad {a : ℕ} (ha : 0 < a) :
    ∑ p ∈ a.primeFactors, Real.log p ≤ Real.log a := by
  have hp : 0 < ∏ p ∈ a.primeFactors, p :=
    prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have hu := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
  have hl := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < ↑(∏ p ∈ a.primeFactors,p))
    (by exact_mod_cast hu : (↑(∏ p ∈ a.primeFactors,p):ℝ) ≤ a)
  rwa [Nat.cast_prod,Real.log_prod (fun p h => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)] at hl

def absSum : ℝ := ∑' n : ℕ, 1/(n:ℝ)^2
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
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def scale (r : ℝ) (x : ℕ) := r * Real.log x

lemma scale_exp (r : ℝ) {x : ℕ} (hx : 0 < x) :
    Real.exp (scale r x) = (x:ℝ)^r := by
  rw [scale,mul_comm,Real.rpow_def_of_pos (by positivity)]

lemma scale_cap (r : ℝ) {x : ℕ} (hx : 0 < x) :
    cap (scale r x) = ⌊(x:ℝ)^r⌋₊ := by rw [cap,scale_exp r hx]

lemma cap_le {r : ℝ} (hr : r ≤ 1) {x : ℕ} (hx : 0 < x) : cap (scale r x) ≤ x := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  rw [scale_cap r hx]
  exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le h hr)
end
end TwinSelberg
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction
open TwinSelberg
open TwinBilinear (log_nat window)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma square_sum (s t : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    (∑ p ∈ Ioc s t, (1:ℝ)/(p:ℝ)^2) ≤ 1/(s:ℝ)-1/t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht]
    push_cast
    have hpos : (0:ℝ) < t := by exact_mod_cast hs.trans ht
    have h : (1:ℝ)/((t:ℝ)+1)^2 ≤ 1/t-1/((t:ℝ)+1) := by
      field_simp;linarith
    linarith
end
end TwinChen
end

section
namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinSelberg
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

def unit (x : ℕ) : ℝ := (Real.log x) ^ ((400:ℝ)⁻¹)

def floorExp (t : ℝ) := ⌊Real.exp t⌋₊

lemma unit_top : Tendsto unit atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(400:ℝ)⁻¹)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma unit_pow (x : ℕ) : (unit x)^400 = Real.log x := by
  simpa [unit] using Real.rpow_inv_natCast_pow (n:=400) (Real.log_natCast_nonneg x) (by decide)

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

def sfWindow (x : ℕ) := (window x).filter (fun p => Squarefree (p+2))

lemma window_data {p x : ℕ} (hp : p ∈ sfWindow x) :
    x < p ∧ p ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) := by
  simp only [sfWindow,window,mem_filter,mem_Ioc] at hp
  tauto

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

lemma log_shift {x p : ℕ} (hx : 2 ≤ x) (hp : p ∈ sfWindow x) :
    Real.log x ≤ Real.log (p+2:ℕ) ∧ Real.log (p+2:ℕ) ≤ Real.log x + 2 := by
  obtain ⟨hl,hu,_⟩ := window_data hp
  exact ⟨Real.log_le_log (by positivity) (by exact_mod_cast (show x≤p+2 by omega)),
    (Real.log_le_log (by positivity)
      (by exact_mod_cast (show p+2 ≤ 3*x by omega) : ((p+2:ℕ):ℝ) ≤ (3*x:ℕ))).trans
      (log_3x (by omega))⟩
end
end TwinCenter
end

section
namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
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
open TwinBilinear (window log_nat)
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
open TwinBilinear (window log_nat)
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
open TwinBilinear (window log_nat)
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
open TwinBilinear (window log_nat)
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
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

theorem sieve {D N R : ℕ} (hD : 1 ≤ D) (ho : Odd D) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Icc 1 N)
    (hfree : ∀ m ∈ P, ∀ q : ℕ, q.Prime → q ≤ R → q ∣ poly D m → q ∣ D) :
    (P.card : ℝ) ≤ (N : ℝ) * (weightW D * (selbergS (2*D) R)⁻¹) + ((R : ℝ) * (Real.log R + 1)) ^ 2 := by
  let d := 2*D
  have hd : 2 ∣ d := dvd_mul_right 2 D
  have hlg_one : ∀ m ∈ P,
      ∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r = 1 :=
    fun m hm => coeff_one D hR (hfree m hm) hD
  have hlg_le_sum : (P.card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N,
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
      ∑ m ∈ Finset.Icc 1 N,
        (∑ r ∈ (sqfreeUpTo R).filter (fun r => r ∣ poly D m), coeff D R r) ^ 2 =
      ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
        coeff D R r₁ * coeff D R r₂ *
          (((Finset.Icc 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 N,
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
          (((Finset.Icc 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) ≤
      (N : ℝ) * (weightW D * (selbergS d R)⁻¹) + ((R : ℝ) * (Real.log R + 1)) ^ 2 := by
    have hdecomp :
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          coeff D R r₁ * coeff D R r₂ *
            (((Finset.Icc 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) =
        (N : ℝ) * (∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            coeff D R r₁ * coeff D R r₂ * rhoD d (Nat.lcm r₁ r₂)) +
          ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
            coeff D R r₁ * coeff D R r₂ *
              ((((Finset.Icc 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) -
                (N : ℝ) * rhoD d (Nat.lcm r₁ r₂)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      ring
    have herr_bound :
        ∑ r₁ ∈ sqfreeUpTo R, ∑ r₂ ∈ sqfreeUpTo R,
          coeff D R r₁ * coeff D R r₂ *
            ((((Finset.Icc 1 N).filter (fun m => Nat.lcm r₁ r₂ ∣ poly D m)).card : ℝ) -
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
              have herr := linear_error (N := N) hD ho hlcm_sq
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
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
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

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}
variable {t : ℝ}

lemma sieve_error_le (hx : 2 ≤ x) (hd : 0 < D) (hD : Real.log D ≤ Real.log x/4)
    (ht : 16 ≤ t) (hu : t ≤ Real.log x/16) :
    ((level t:ℝ)*(Real.log (level t)+1))^2 ≤ (x:ℝ)/D/t^2 := by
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

theorem sieve_bound (hx : 2 ≤ x) (hd : 0 < D) (ho : Odd D)
    (hD : Real.log D ≤ Real.log x/4) (ht : 0 < t) (hu : t ≤ Real.log x/16)
    (P : Finset ℕ) (hP : P ⊆ Icc 1 (3*x/D))
    (hf : ∀ w ∈ P, ∀ q : ℕ, q.Prime → Real.log q ≤ t/2 → q ∣ poly D w → q ∣ D) :
    (P.card:ℝ) ≤ 800*x*(weightW D)^3/(D*t^2) := by
  have hw := weight_one D
  have hwp := weight_pos D
  have h3 : ((3*x/D:ℕ):ℝ) ≤ 3*x/(D:ℝ) := by
    simpa using (Nat.cast_div_le (α:=ℝ) (m:=3*x) (n:=D))
  have hw3 := one_le_pow₀ (n:=3) hw
  rcases le_total t 16 with ht'|ht'
  · have h1 := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hP)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h1
    refine (h1.trans h3).trans ?_
    field_simp
    nlinarith [sq_nonneg (16-t)]
  obtain ⟨hz,_,hz'⟩ := level_spec ht'
  have h1 := sieve hd ho hz P hP fun w hw q hq hq' =>
    hf w hw q hq ((Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hq')).trans hz')
  refine h1.trans ((add_le_add (mul_le_mul h3 (level_control hd ho ht')
    (mul_nonneg hwp.le (inv_nonneg.mpr (selbergS_pos (dvd_mul_right 2 D) hz).le))
    (by positivity)) (sieve_error_le hx hd hD ht' hu)).trans ?_)
  field_simp
  linarith
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def covered (p D : ℕ) (t : ℝ) : Prop :=
  ∀ q ∈ (p+2).primeFactors, Real.log q ≤ t → q ∣ D

def family (x D : ℕ) (t : ℝ) := (window x).filter fun p => D ∣ p+2 ∧ covered p D t
variable {t : ℝ}

lemma family_repr (hp : p ∈ family x D t) :
    D*((p+2)/D) = p+2 ∧ x < p ∧ p ≤ 2*x ∧ p.Prime := by
  obtain ⟨hp,hd,_⟩ := mem_filter.mp hp
  obtain ⟨hw,hp⟩ := mem_filter.mp hp
  exact ⟨Nat.mul_div_cancel' hd,(mem_Ioc.mp hw).1,(mem_Ioc.mp hw).2,hp⟩

theorem family_bound (hx : 2 ≤ x) (hD : Real.log D ≤ Real.log x/4) (ht : 0 < t)
    (hu : t ≤ Real.log x/16) :
    ((family x D t).card:ℝ) ≤ 800*x*(weightW D)^3/(D*t^2) := by
  have hw := weight_pos D
  rcases (family x D t).eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  have hd := Nat.pos_of_dvd_of_pos (mem_filter.mp hp).2.1 (by omega : 0 < p+2)
  have ho : Odd D := by
    obtain ⟨he,hl,_,hp'⟩ := family_repr hp
    have hu : Odd (p+2) := (hp'.odd_of_ne_two (by omega)).add_even (by decide)
    rw [← he] at hu
    exact (Nat.odd_mul.mp hu).1
  let f : ℕ → ℕ := fun p => (p+2)/D
  let P := (family x D t).image f
  have hcard : P.card = (family x D t).card := by
    refine card_image_of_injOn ?_
    intro r hr s hs he
    have hh := congrArg (fun i => D*i) he
    change D*((r+2)/D) = D*((s+2)/D) at hh
    rw [(family_repr hr).1,(family_repr hs).1] at hh
    omega
  rw [← hcard]
  apply sieve_bound hx hd ho hD ht hu
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
    have hv' := (mem_filter.mp hr).2.1
    have hu := (family_repr hr).2.2.1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hv') hd,
      Nat.div_le_div_right (by omega : r+2 ≤ 3*x)⟩
  intro w hw q hq hq' hqm
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
  obtain ⟨he,hl,_,hr'⟩ := family_repr hr
  change q ∣ poly D ((r+2)/D) at hqm
  rw [poly,he,if_neg (by omega),Nat.add_sub_cancel] at hqm
  rcases hq.dvd_mul.mp hqm with h|h
  · have hq2 : q ∣ r+2 := (dvd_mul_of_dvd_right h D).trans (dvd_of_eq he)
    exact (mem_filter.mp hr).2.2 q (Nat.mem_primeFactors.mpr ⟨hq,hq2,by omega⟩) (by linarith)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hr').mp h
  subst q
  have hh := Real.log_le_log (show (0:ℝ)<x by positivity) (Nat.cast_le.mpr hl.le)
  linarith
end
end TwinNair
end

section
namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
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
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}
variable {J : ℕ}

def admissible (x J : ℕ) := 16 ≤ J ∧ scale x J < Real.log 2

theorem has_admissible (x : ℕ) : ∃ J, admissible x J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 16 (Real.log x / Real.log 2))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hJ
  have h3 : 16 < J := by exact_mod_cast h1
  refine ⟨J,h3.le,?_⟩
  rw [scale, div_lt_iff₀ (by positivity : (0:ℝ) < J),mul_comm]
  exact (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h2

lemma scale_pos (hx : 2 ≤ x) (hj : 0 < j) : 0 < scale x j := by
  exact div_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega))) (Nat.cast_pos.mpr hj)

lemma scale_le (x : ℕ) (hj : 16 ≤ j) : scale x j ≤ Real.log x / 16 := by
  have h : (16:ℝ) ≤ j := by exact_mod_cast hj
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg x) (by norm_num) h

lemma initial_anti (m : ℕ) {s t : ℝ} (h : t ≤ s) : initial m t ⊆ initial m s :=
  fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.trans h⟩

lemma last_empty (hJ : admissible x J) (m : ℕ) : initial m (scale x J) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  have hp := Nat.prime_of_mem_primeFactors h1
  have h3 : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
  exact ((Real.log_le_log (by norm_num) h3).trans h2).not_gt hJ.2

def levels (x m J : ℕ) := (Icc 16 J).filter fun j =>
  size (initial m (scale x j)) ≤ Real.log x / 4

lemma levels_ne (hJ : admissible x J) (m : ℕ) : (levels x m J).Nonempty := by
  refine ⟨J,mem_filter.mpr ⟨mem_Icc.mpr ⟨hJ.1,le_rfl⟩,?_⟩⟩
  rw [last_empty hJ,size,sum_empty]
  exact div_nonneg (Real.log_natCast_nonneg _) (by norm_num)
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def suitable (m x j : ℕ) (A : Finset ℕ) : Prop :=
  initial m (scale x j) ⊆ A ∧ A ⊆ initial m (2*scale x j) ∧
  size A ≤ Real.log x/4 ∧ (j = 16 ∨ Real.log x/8 ≤ size A)

lemma previous_scale (x : ℕ) (hj : 16 < j) :
    scale x j ≤ scale x (j-1) ∧ scale x (j-1) ≤ 2 * scale x j := by
  have h : (16:ℝ) < j := by exact_mod_cast hj
  have ht : (0:ℝ) < (j:ℝ)-1 := by linarith
  have hv : (0:ℝ) < j := by linarith
  rw [scale,scale, Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  refine ⟨div_le_div_of_nonneg_left (Real.log_natCast_nonneg x) ht (by linarith),?_⟩
  field_simp
  nlinarith [Real.log_natCast_nonneg x]

theorem choose_level {J : ℕ} (hJ : admissible x J) (m : ℕ) :
    ∃ j ∈ Icc 16 J, ∃ A : Finset ℕ, suitable m x j A := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image (levels x m J) id (levels_ne hJ m)
  obtain ⟨hI,hsize⟩ := mem_filter.mp hj
  refine ⟨j,hI,?_⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hI
  rcases eq_or_lt_of_le h1 with h | h
  · exact ⟨_,Subset.rfl,initial_anti m (le_mul_of_one_le_left
      (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)),hsize,.inl h.symm⟩
  have hb : Real.log x/4 < size (initial m (scale x (j-1))) := by
    by_contra! hn
    have hm : j ≤ j-1 := hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩)
    omega
  obtain ⟨hu,hv⟩ := previous_scale x h
  obtain ⟨T,ha,hb,hl,hh⟩ := select_between (u:=Real.log x/8) (initial_anti m hu)
    (by linarith) (by linarith) (fun q hq =>
      (mem_filter.mp hq).2.trans (hv.trans (by linarith [scale_le x h1])))
  exact ⟨T,ha,hb.trans (initial_anti m hv),by linarith,.inr hl⟩
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def eligible (x j : ℕ) := x.primesLE.filter fun q : ℕ => Real.log q ≤ 2*scale x j

lemma suitable.subset (h : suitable m x j A) : A ⊆ m.primeFactors :=
  h.2.1.trans (filter_subset _ _)

lemma suitable.prime (h : suitable m x j A) : ∀ q ∈ A, Nat.Prime q :=
  fun _ hq => Nat.prime_of_mem_primeFactors (h.subset hq)

lemma suitable.eligible (hx : 2 ≤ x) (hj : 16 ≤ j) (h : suitable m x j A) :
    A ⊆ TwinNair.eligible x j := by
  intro q hq
  have he := (mem_filter.mp (h.2.1 hq)).2
  have hp := h.prime q hq
  have hle : Real.log q ≤ Real.log x := by
    linarith [scale_le x hj,Real.log_natCast_nonneg x]
  have hqx := (Real.log_le_log_iff (Nat.cast_pos.mpr hp.pos)
    (show (0:ℝ)<x by positivity)).mp hle
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp hqx,hp⟩,he⟩

lemma suitable.family (hp : p ∈ window x) (h : suitable (p+2) x j A) :
    p ∈ TwinNair.family x (value A) (scale x j) := by
  refine mem_filter.mpr ⟨hp,value_dvd h.subset,?_⟩
  intro q hq hs
  exact dvd_prod_of_mem (fun i : ℕ => i) (h.1 (mem_filter.mpr ⟨hq,hs⟩))

lemma suitable.rest (hx : 3 ≤ x) (hj : 16 ≤ j) (hp : p ∈ window x)
    (h : suitable (p+2) x j A) :
    ((p+2).primeFactors \ A).card ≤ 2*j := by
  let s := (p+2).primeFactors \ A
  have h1 : (s.card:ℝ) * scale x j ≤ size s := by
    have hh : ∀ q ∈ s, scale x j ≤ Real.log q := by
      intro q hq
      obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
      exact le_of_not_ge fun he => hn (h.1 (mem_filter.mpr ⟨hq,he⟩))
    have hu := sum_le_sum hh
    simpa [size] using hu
  have h2 := size_le (show 0 < p+2 by omega) (show s ⊆ (p+2).primeFactors from sdiff_subset)
  have hv := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have h3 : Real.log (p+2:ℕ) ≤ 2*Real.log x := by
    rw [show (2:ℝ)*Real.log x = Real.log (x^2:ℕ) by rw [Nat.cast_pow, Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (by nlinarith))
  have h4 : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have he : (s.card:ℝ) * (Real.log x / j) ≤ 2*Real.log x := h1.trans (h2.trans h3)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity),mul_right_comm] at he
  have hh := (mul_le_mul_iff_left₀ h4).mp he
  exact_mod_cast hh
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def bounded (w : ℕ → ℝ) : Prop := ∀ q : ℕ, q.Prime → 0 ≤ w q ∧ w q ≤ 4

def active (x j : ℕ) := (eligible x j).powerset.filter fun A =>
  size A ≤ Real.log x/4 ∧ (j = 16 ∨ Real.log x/8 ≤ size A)

def packet (w : ℕ → ℝ) (j : ℕ) (A : Finset ℕ) := 4^(2*j) * ∏ q ∈ A, w q

def submass (x j : ℕ) (w : ℕ → ℝ) (p : ℕ) :=
  ∑ A ∈ active x j, if p ∈ family x (value A) (scale x j) then packet w j A else 0

def W (w : ℕ → ℝ) (m : ℕ) := ∏ q ∈ m.primeFactors, w q

lemma eligible_prime (hq : q ∈ eligible x j) : q.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2

lemma active_prime (ha : A ∈ active x j) : ∀ q ∈ A, Nat.Prime q :=
  fun _ hq => eligible_prime (mem_powerset.mp (mem_filter.mp ha).1 hq)
variable {w : ℕ → ℝ}

lemma W_nn (hw : bounded w) (m : ℕ) : 0 ≤ W w m :=
  prod_nonneg fun _ hq => (hw _ (Nat.prime_of_mem_primeFactors hq)).1

lemma packet_nn (hw : bounded w) (ha : A ∈ active x j) : 0 ≤ packet w j A :=
  mul_nonneg (by positivity) (prod_nonneg fun _ hq => (hw _ (active_prime ha _ hq)).1)

lemma submass_nn (hw : bounded w) (x j p : ℕ) : 0 ≤ submass x j w p :=
  sum_nonneg fun _ ha => by split <;> first | exact packet_nn hw ha | exact le_rfl

lemma suitable.bound (hx : 3 ≤ x) (hj : 16 ≤ j) (hp : p ∈ window x)
    (h : suitable (p+2) x j A) (hw : bounded w) :
    W w (p+2) ≤ packet w j A := by
  rw [W,← prod_sdiff h.subset,packet]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ hq => (hw _ (h.prime _ hq)).1)
  have ht : (∏ q ∈ (p+2).primeFactors \ A, w q) ≤
      ∏ _q ∈ (p+2).primeFactors \ A, (4:ℝ) :=
    prod_le_prod (fun _ hq => (hw _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)).1)
      (fun _ hq => (hw _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)).2)
  rw [prod_const] at ht
  exact ht.trans (pow_le_pow_right₀ (by norm_num) (h.rest hx hj hp))
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}
variable {w : ℕ → ℝ} {J : ℕ}

theorem split_weight (hx : 3 ≤ x) (hw : bounded w) (hp : p ∈ window x)
    (hJ : admissible x J) : W w (p+2) ≤ ∑ j ∈ Icc 16 J, submass x j w p := by
  obtain ⟨j,hj,A,h⟩ := choose_level hJ (p+2)
  have hu := (mem_Icc.mp hj).1
  have he : A ∈ active x j :=
    mem_filter.mpr ⟨mem_powerset.mpr (h.eligible (by omega) hu),h.2.2⟩
  refine le_trans ?_ (single_le_sum (f:=fun j => submass x j w p)
    (fun _ _ => submass_nn hw _ _ _) hj)
  unfold submass
  refine (h.bound hx hu hp hw).trans ?_
  nth_rw 1 [← if_pos (e:= (0:ℝ)) (h.family hp) (t:=packet w j A)]
  exact single_le_sum (f := fun B => if p ∈ family x (value B) (scale x j) then packet w j B else 0)
    (fun B hb => by split <;> first | exact packet_nn hw hb | exact le_rfl) he

def box (w : ℕ → ℝ) (A : Finset ℕ) :=
  (∏ q ∈ A, w q) * (weightW (value A))^3 / value A

lemma submass_eq (x j : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ window x, submass x j w p) =
    ∑ A ∈ active x j, ((family x (value A) (scale x j)).card:ℝ) * packet w j A := by
  unfold submass
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  have he : (window x).filter (fun p => p ∈ family x (value A) (scale x j)) =
      family x (value A) (scale x j) := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (filter_subset _ _))
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]

theorem submass_le (hx : 3 ≤ x) (hw : bounded w) (hj : 16 ≤ j) :
    (∑ p ∈ window x, submass x j w p) ≤
      800*x/(Real.log x)^2 * ∑ A ∈ active x j, (j:ℝ)^2 * 4^(2*j) * box w A := by
  rw [submass_eq,mul_sum]
  refine sum_le_sum fun A ha => ?_
  have hp := active_prime ha
  have hd := value_pos hp
  have he : Real.log (value A) ≤ Real.log x/4 := by
    rw [log_value hp]
    exact (mem_filter.mp ha).2.1
  have h2 : 2 ≤ x := by omega
  have hl := Real.log_pos (Nat.one_lt_cast.mpr h2)
  have hv := family_bound h2 he (scale_pos h2 (by omega : 0 < j)) (scale_le x hj)
  refine (mul_le_mul_of_nonneg_right hv (packet_nn hw ha)).trans_eq ?_
  unfold packet box scale
  field_simp
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def exponent (x j : ℕ) (A : Finset ℕ) := 64 * size A / scale x j

lemma size_nonneg (A : Finset ℕ) : 0 ≤ size A :=
  sum_nonneg fun q _ => Real.log_natCast_nonneg q

lemma exponent_lower (hx : 3 ≤ x) (hj : 16 ≤ j) (ha : A ∈ active x j) :
    8*(j:ℝ) ≤ 128 + exponent x j A := by
  have hu := scale_pos (by omega : 2 ≤ x) (by omega : 0 < j)
  unfold exponent
  rcases (mem_filter.mp ha).2.2 with h|h
  · have he : (j:ℝ) = 16 := by exact_mod_cast h
    linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (size_nonneg A)) hu.le]
  have hh : 8*(j:ℝ) ≤ 64*size A/scale x j := by
    rw [le_div_iff₀ hu,scale]
    have e : 8*(j:ℝ)*(Real.log x/j) = 8*Real.log x := by field_simp
    linarith
  linarith

lemma tilt (hx : 3 ≤ x) (hj : 16 ≤ j) (ha : A ∈ active x j) :
    (j:ℝ)^2 * 4^(2*j) ≤ Real.exp (128 - (j:ℝ)) * Real.exp (exponent x j A) := by
  have hp : (0:ℝ)<j := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_exp]
  push_cast
  have he : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  linarith [exponent_lower hx hj ha,Real.log_le_sub_one_of_pos hp,
    mul_le_mul_of_nonneg_left he hp.le]
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def atom (w : ℕ → ℝ) (t : ℝ) (q : ℕ) : ℝ :=
  Real.exp (64 * Real.log q / t) * ((q:ℝ)/(q-1:ℝ))^3 * w q / q
variable {w : ℕ → ℝ} {t : ℝ}

lemma atom_nn (hw : bounded w) (t : ℝ) (hp : q.Prime) : 0 ≤ atom w t q := by
  have hv : (1:ℝ)<q := Nat.one_lt_cast.mpr hp.one_lt
  have he := (hw q hp).1
  unfold atom
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) _)) he) (Nat.cast_nonneg _)

lemma box_nn (hw : bounded w) (ha : A ∈ active x j) : 0 ≤ box w A :=
  div_nonneg (mul_nonneg (prod_nonneg fun _ hq => (hw _ (active_prime ha _ hq)).1)
    (pow_nonneg (weight_pos _).le _)) (Nat.cast_nonneg _)

lemma atom_product (ha : A ∈ active x j) (w : ℕ → ℝ) :
    Real.exp (exponent x j A) * box w A = ∏ q ∈ A, atom w (scale x j) q := by
  have hb : (value A).primeFactors = A := Nat.primeFactors_prod (active_prime ha)
  rw [box,weightW,hb,exponent,size,mul_sum,sum_div,Real.exp_sum,←prod_pow]
  unfold atom value
  rw [Nat.cast_prod,prod_div_distrib,prod_mul_distrib,prod_mul_distrib]
  ring

theorem sum_active (hx : 3 ≤ x) (hj : 16 ≤ j) (hw : bounded w) :
    (∑ A ∈ active x j, (j:ℝ)^2 * 4^(2*j) * box w A) ≤
      Real.exp (128-(j:ℝ)) * ∏ q ∈ eligible x j, (1+atom w (scale x j) q) := by
  rw [prod_one_add,mul_sum]
  have hh : active x j ⊆ (eligible x j).powerset := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh (fun A ha _ => mul_nonneg
    (Real.exp_pos _).le (prod_nonneg fun _ hq => atom_nn hw _
      (eligible_prime (mem_powerset.mp ha hq)))))
  refine sum_le_sum fun A ha => ?_
  rw [← atom_product ha,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (tilt hx hj ha) (box_nn hw ha)
end
end TwinNair
end

section
namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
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

lemma exp_gap {u : ℝ} (hu : u ≤ 128) (hn : 0 ≤ u) :
    Real.exp u-1 ≤ u * Real.exp 128 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hn]
variable {w : ℕ → ℝ} {t : ℝ}

lemma atom_bound (hw : bounded w) (ht : 0 < t) (hq : q.Prime) (h : Real.log q ≤ 2*t) :
    atom w t q ≤ w q / q + 56*(1/(q:ℝ)^2) +
      2048*Real.exp 128/t*(Real.log q/q) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hp : (0:ℝ) < q := by linarith
  let u := 64 * Real.log q/t
  have hn : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num)
    (Real.log_natCast_nonneg _)) ht.le
  have hu : u ≤ 128 := by unfold u;rw [div_le_iff₀ ht];linarith
  have hh := exp_gap hu hn
  have he : 0 ≤ Real.exp u - 1 := by rw [sub_nonneg,Real.one_le_exp_iff];exact hn
  obtain ⟨h8,h14⟩ := cubic h2
  obtain ⟨ha,hb⟩ := hw q hq
  have hh1 : Real.exp u * ((q:ℝ)/(q-1:ℝ))^3 ≤ 1 + (14/q + 8*u*Real.exp 128) := by
    linarith [mul_le_mul_of_nonneg_left h8 he]
  have hh2 : 0 ≤ 14/(q:ℝ) + 8*u*Real.exp 128 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hh1 ha
  refine (div_le_div_of_nonneg_right (h3.trans
    (show (1+(14/q + 8*u*Real.exp 128))*w q ≤ w q+(14/q+8*u*Real.exp 128)*4 by
      linarith [mul_le_mul_of_nonneg_left hb hh2])) hp.le).trans_eq ?_
  unfold u
  field_simp
  ring
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}

def harmonic (w : ℕ → ℝ) (x : ℕ) := ∑ q ∈ x.primesLE, w q / q

def cost := 56*absSum + 2048*Real.exp 128*42

lemma prime_weight (x j : ℕ) (ht : 0 < scale x j) :
    ∑ q ∈ eligible x j, Real.log q / q ≤ 42 * scale x j := by
  rcases (eligible x j).eq_empty_or_nonempty with h|⟨q,hq⟩
  · rw [h,sum_empty];positivity
  have hh := (mem_filter.mp hq).2
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (eligible_prime hq).two_le
  have hl := Real.log_le_log (by norm_num) hq2
  refine (ShiftedPrimeBrun.weighted_window le_rfl (by positivity : 0 ≤ 2*scale x j)
    (s:=eligible x j) (fun r hr => ⟨eligible_prime hr,
    Real.log_pos (Nat.one_lt_cast.mpr (eligible_prime hr).one_lt),(mem_filter.mp hr).2⟩)).trans ?_
  linarith [Real.log_two_gt_d9]
variable {w : ℕ → ℝ}

theorem euler_sum (hw : bounded w) (ht : 0 < scale x j) :
    (∑ q ∈ eligible x j, atom w (scale x j) q) ≤ harmonic w x + cost := by
  refine le_trans (sum_le_sum fun q hq =>
    atom_bound hw ht (eligible_prime hq) (mem_filter.mp hq).2) ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,cost,← add_assoc]
  have hh : (∑ q ∈ eligible x j, w q / q) ≤ harmonic w x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
      div_nonneg (hw q (Nat.mem_primesLE.mp hq).2).1 (Nat.cast_nonneg _)
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  refine add_le_add (add_le_add hh (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun n _ => by positivity)) (by norm_num))) ?_
  refine (mul_le_mul_of_nonneg_left (prime_weight x j ht) (by positivity :
    0 ≤ 2048*Real.exp 128/scale x j)).trans_eq ?_
  field_simp

theorem euler_product (hw : bounded w) (ht : 0 < scale x j) :
    (∏ q ∈ eligible x j, (1+atom w (scale x j) q)) ≤ Real.exp (harmonic w x + cost) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (euler_sum hw ht))
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ hq => add_nonneg zero_le_one (atom_nn hw _ (eligible_prime hq)))
    (fun _ _ => (add_comm ..).trans_le (Real.add_one_le_exp _))
end
end TwinNair

namespace TwinNair
open Filter Finset TwinUpper TwinCenter TwinProduct
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r m D j R n : ℕ} {P I A : Finset ℕ} {h f : ℕ → ℝ}
variable {w : ℕ → ℝ} {J : ℕ}

lemma decay_sum (J : ℕ) : ∑ j ∈ Icc 16 J, Real.exp (128-(j:ℝ)) ≤ Real.exp 128 * 2 := by
  have hh : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le (by linarith : Real.exp (-1) < 1)
  have h1 := h.summable.sum_le_tsum (Icc 16 J) (fun n _ => pow_nonneg (Real.exp_pos _).le n)
  rw [h.tsum_eq] at h1
  have h2 : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1-Real.exp (-1))]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos 128).le)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun j _ => by
    rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring)

lemma sum_layers (hx : 3 ≤ x) (hw : bounded w) (J : ℕ) :
    (∑ j ∈ Icc 16 J, ∑ p ∈ window x, submass x j w p) ≤
      800*x/(Real.log x)^2 * (Real.exp 128 * 2 * Real.exp (harmonic w x + cost)) := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (decay_sum J) (Real.exp_pos (harmonic w x + cost)).le)
    (by positivity : 0 ≤ 800*x/(Real.log x)^2)
  refine le_trans ?_ hh
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h1 := (mem_Icc.mp hj).1
  have ht := scale_pos (by omega : 2 ≤ x) (by omega : 0 < j)
  exact (submass_le hx hw h1).trans (mul_le_mul_of_nonneg_left ((sum_active hx h1 hw).trans
    (mul_le_mul_of_nonneg_left (euler_product hw ht) (Real.exp_pos _).le)) (by positivity))

def C := 1600 * Real.exp 128 * Real.exp cost

lemma C_pos : 0 < C := by unfold C;positivity

theorem majorant (hx : 3 ≤ x) (hw : bounded w) :
    (∑ p ∈ window x, W w (p+2)) ≤ C*x/(Real.log x)^2 * Real.exp (harmonic w x) := by
  obtain ⟨J,hJ⟩ := has_admissible x
  refine (sum_le_sum fun p hp => split_weight hx hw hp hJ).trans ?_
  rw [sum_comm]
  refine (sum_layers hx hw J).trans_eq ?_
  rw [C,Real.exp_add]
  ring
end
end TwinNair
end

section
namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

def wave (s : ℝ) (q : ℕ) := 2 * |Real.sin (s * Real.log q)|

def interval (x : ℕ) (a b : ℝ) := x.primesLE.filter fun q : ℕ =>
  a < Real.log q ∧ Real.log q ≤ b

def mass (x : ℕ) (s a b : ℝ) := ∑ q ∈ interval x a b, wave s q / q

lemma wave_nn (s : ℝ) (q : ℕ) : 0 ≤ wave s q := by unfold wave;positivity

lemma wave_two (s : ℝ) (q : ℕ) : wave s q ≤ 2 := by
  unfold wave
  linarith [Real.abs_sin_le_one (s*Real.log q)]

lemma wave_bounded (s : ℝ) : bounded (wave s) :=
  fun q _ => ⟨wave_nn s q,(wave_two s q).trans (by norm_num)⟩

lemma wave_linear (hs : 0 ≤ s) (q : ℕ) : wave s q ≤ 2*s*Real.log q := by
  have h := Real.abs_sin_le_abs (x:=s*Real.log q)
  rw [abs_of_nonneg (mul_nonneg hs (Real.log_natCast_nonneg _))] at h
  unfold wave
  linarith

lemma mem_interval : q ∈ interval x a b ↔
    q ≤ x ∧ q.Prime ∧ a < Real.log q ∧ Real.log q ≤ b := by
  simp only [interval,mem_filter,Nat.mem_primesLE,and_assoc]

lemma log_interval (x : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ interval x a b, Real.log q/q ≤ b-a+10 :=
  ShiftedPrimeBrun.weighted_window ha hab (fun _ hq => (mem_interval.mp hq).2)

lemma mass_add (x : ℕ) (s : ℝ) (ha : a ≤ b) (hb : b ≤ t) :
    mass x s a b + mass x s b t = mass x s a t := by
  have hd : Disjoint (interval x a b) (interval x b t) := by
    rw [disjoint_left]
    exact fun q h1 h2 => ((mem_interval.mp h2).2.2.1).not_ge (mem_interval.mp h1).2.2.2
  have hu : interval x a b ∪ interval x b t = interval x a t := by
    ext q
    simp only [mem_union,mem_interval]
    grind
  unfold mass
  rw [← sum_union hd,hu]
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

lemma linear_mass (x : ℕ) (hs : 0 ≤ s) (hb : 0 ≤ b) : mass x s 0 b ≤ 2*s*(b+10) := by
  have h := mul_le_mul_of_nonneg_left (log_interval x le_rfl hb) (by positivity : 0 ≤ 2*s)
  rw [sub_zero,mul_sum] at h
  refine le_trans (sum_le_sum ?_) h
  intro q hq
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (wave_linear hs q) (by positivity)

lemma part_mass {c : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ q ∈ interval x a b, wave s q ≤ c) :
    mass x s a b ≤ c/a*(b-a+10) := by
  have h := mul_le_mul_of_nonneg_left (log_interval x ha.le hab) (div_nonneg hc ha.le)
  rw [mul_sum] at h
  refine le_trans (sum_le_sum ?_) h
  intro q hq
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((hw q hq).trans ?_) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  exact mul_le_mul_of_nonneg_left (mem_interval.mp hq).2.2.1.le hc

lemma wave_low (k : ℕ) (hs : 0 < s) (he : s*y = Real.pi)
    (h1 : (k:ℝ)*y < Real.log q) (h2 : Real.log q ≤ (k:ℝ)*y+y/8) :
    wave s q ≤ 1 := by
  have hl := mul_lt_mul_of_pos_left h1 hs
  have hu := mul_le_mul_of_nonneg_left h2 hs.le
  have hv : s*((k:ℝ)*y) = k*Real.pi := by rw [←he];ring
  have ht : 0 ≤ s*Real.log q-k*Real.pi := by linarith
  have ht' : s*Real.log q-k*Real.pi ≤ 1/2 := by
    linarith [Real.pi_lt_four]
  have hsin := Real.abs_sin_le_abs (x:=s*Real.log q-k*Real.pi)
  rw [abs_of_nonneg ht] at hsin
  have e := Real.sin_add_nat_mul_pi (s*Real.log q-k*Real.pi) k
  rw [sub_add_cancel] at e
  rw [wave,e,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

lemma block_mass (x : ℕ) (hs : 0 < s) (hy : 1200 ≤ y) (he : s*y = Real.pi)
    (hk : 1 ≤ k) :
    mass x s (k*y) ((k+1:ℕ)*y) ≤ (19/10)/(k:ℝ) := by
  have hp : 0 < y := by linarith
  have h0 : 0 < k := hk
  have hA : 0 < (k:ℝ)*y := by positivity
  have hB : (k:ℝ)*y ≤ k*y+y/8 := by linarith
  have hC : (k:ℝ)*y+y/8 ≤ (k+1:ℕ)*y := by push_cast;linarith
  rw [←mass_add x s hB hC]
  have h1 := part_mass (x:=x) (s:=s) zero_le_one hA hB fun q hq =>
    wave_low k hs he (mem_interval.mp hq).2.2.1 (mem_interval.mp hq).2.2.2
  have h2 := part_mass (x:=x) (s:=s) (by norm_num : (0:ℝ) ≤ 2) (hA.trans_le hB)
    hC fun q _ => wave_two s q
  have h3 := h2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hA hB) (by linarith))
  refine (add_le_add h1 h3).trans ?_
  push_cast
  field_simp
  linarith

lemma inverse_step (hk : 1 ≤ k) :
    1/(k:ℝ) + (Real.log k - 1/k) ≤ Real.log (k+1:ℕ) - 1/(k+1:ℕ) := by
  have hk' : (0:ℝ) < k := by positivity
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<k/(k+1:ℕ) by positivity)
  rw [Real.log_div hk'.ne' (by positivity)] at h
  have e : (k:ℝ)/(k+1:ℕ)-1 = -1/(k+1:ℕ) := by push_cast;field_simp;ring
  rw [e,neg_div] at h
  linarith

theorem sine_periods (x : ℕ) (hs : 0 < s) (hy : 1200 ≤ y) (he : s*y = Real.pi)
    (hk : 1 ≤ k) :
    mass x s 0 (k*y) ≤ 10 + 19/10 * (1+Real.log k - 1/k) := by
  have hp : 0 < y := by linarith
  induction k, hk using Nat.le_induction with
  | base =>
    have hu : s ≤ 1/100 := by nlinarith [Real.pi_lt_four]
    norm_num
    exact (linear_mass x hs.le hp.le).trans (by linarith [Real.pi_lt_four])
  | succ k hk ih =>
    have hb : (k:ℝ)*y ≤ (k+1:ℕ)*y := by push_cast;linarith
    rw [← mass_add x s (by positivity) hb]
    refine (add_le_add ih (block_mass x hs hy he hk)).trans ?_
    rw [show (19/10:ℝ)/k = 19/10*(1/k:ℝ) by ring]
    linarith [inverse_step hk]
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

lemma mass_eq (x : ℕ) (s : ℝ) (hb : Real.log x ≤ b) :
    mass x s 0 b = TwinNair.harmonic (wave s) x := by
  have h : interval x 0 b = x.primesLE := by
    ext q
    rw [mem_interval,Nat.mem_primesLE]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_,?_⟩⟩
    · exact Real.log_pos (Nat.one_lt_cast.mpr h.2.one_lt)
    exact (Real.log_le_log (Nat.cast_pos.mpr h.2.pos) (Nat.cast_le.mpr h.1)).trans hb
  rw [mass,h,TwinNair.harmonic]

lemma harmonic_small (hx : 3 ≤ x) (ht : 1 ≤ t) (hu : t ≤ Real.log x/400) :
    TwinNair.harmonic (wave (t/Real.log x)) x ≤ 14+19/10*Real.log t := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have ht' : 0 < t := by linarith
  let s := t/Real.log x
  let y := Real.pi / s
  have hs : 0 < s := div_pos ht' hl
  have hy : 1200 ≤ y := by
    unfold y
    rw [le_div_iff₀ hs]
    have h1 : s ≤ 1/400 := (div_le_iff₀ hl).mpr (by linarith)
    linarith [Real.pi_gt_three]
  have he : s*y = Real.pi := mul_div_cancel₀ _ hs.ne'
  let k := ⌊t⌋₊ + 1
  have hk : 1 ≤ k := by unfold k;omega
  have hkt : t < k := by unfold k;push_cast;exact Nat.lt_floor_add_one t
  have hkb : Real.log x ≤ (k:ℝ)*y := by
    rw [← mul_le_mul_iff_right₀ hs, show s * Real.log x = t from div_mul_cancel₀ _ hl.ne',
      mul_left_comm,he]
    exact hkt.le.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three]))
  have hkt' : (k:ℝ) ≤ 2*t := by unfold k;push_cast;linarith [Nat.floor_le ht'.le]
  have hlog := Real.log_le_log (by positivity) hkt'
  rw [Real.log_mul (by norm_num) ht'.ne'] at hlog
  rw [← mass_eq _ _ hkb]
  exact (sine_periods x hs hy he hk).trans (by
    linarith [Real.log_two_lt_d9, show (0:ℝ) ≤ 1/k by positivity])
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

def atten (x : ℕ) (t : ℝ) := min 1 (Real.sqrt (Real.log x) / t)

def total (x : ℕ) (P : Finset ℕ) (t : ℝ) :=
  (Real.log x)^2/x * ∑ p ∈ P, W (wave (t/Real.log x)) (p+2)
variable {P : Finset ℕ}

lemma atten_nn (x : ℕ) (ht : 0 ≤ t) : 0 ≤ atten x t :=
  le_min zero_le_one (div_nonneg (Real.sqrt_nonneg _) ht)

lemma total_nn (x : ℕ) (P : Finset ℕ) (t : ℝ) : 0 ≤ total x P t :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => W_nn (wave_bounded _) _)

lemma total_bound (hx : 3 ≤ x) (hP : P ⊆ window x) (t : ℝ) :
    total x P t ≤ C * Real.exp (TwinNair.harmonic (wave (t/Real.log x)) x) := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hs := sum_le_sum_of_subset_of_nonneg hP (f := fun p => W (wave (t/Real.log x)) (p+2))
    (fun p _ _ => W_nn (wave_bounded _) _)
  refine (mul_le_mul_of_nonneg_left (hs.trans (majorant hx (wave_bounded _)))
    (by positivity : 0 ≤ (Real.log x)^2/x)).trans_eq ?_
  field_simp

lemma total_low (hx : 3 ≤ x) (hP : P ⊆ window x) (ht : 1 ≤ t)
    (hu : t ≤ Real.log x/400) :
    atten x t * total x P t ≤ (C*Real.exp 14)*t^(19/10:ℝ) := by
  have ht' : 0 < t := by linarith
  refine le_trans (mul_le_of_le_one_left (total_nn x P t) (min_le_left _ _)) ?_
  refine (total_bound hx hP t).trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (harmonic_small hx ht hu)) C_pos.le).trans_eq ?_)
  rw [Real.exp_add,Real.rpow_def_of_pos ht']
  ring_nf

lemma total_crude (hx : 3 ≤ x) (hP : P ⊆ window x) (t : ℝ) :
    total x P t ≤ (C*Real.exp (2*balance 2))*(Real.log x)^2 := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have h1 : TwinNair.harmonic (wave (t/Real.log x)) x ≤ 2*primeRecip x := by
    rw [TwinNair.harmonic,primeRecip,mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (wave_two _ _) (Nat.cast_nonneg _)
  have h := h1.trans (mul_le_mul_of_nonneg_left (reciprocal_bound (by omega : 2 ≤ x))
    (by norm_num))
  refine (total_bound hx hP t).trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr h) C_pos.le).trans_eq ?_)
  rw [mul_add,Real.exp_add, two_mul,Real.exp_add,Real.exp_log hl]
  ring
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}
variable {P : Finset ℕ}

def major := C*Real.exp 14 + C*Real.exp (2*balance 2)*3200000

lemma major_pos : 0 < major := by
  have h := C_pos
  unfold major
  positivity

lemma total_high (hx : 3 ≤ x) (hP : P ⊆ window x) (ht : 1 ≤ t)
    (hu : Real.log x/400 ≤ t) :
    atten x t * total x P t ≤ (C*Real.exp (2*balance 2)*3200000)*t^(19/10:ℝ) := by
  have ht' : 0 < t := by linarith
  have hl := Real.log_natCast_nonneg x
  have h1 : Real.sqrt (Real.log x) ≤ 20 * Real.sqrt t := by
    have h := Real.sqrt_le_sqrt (show Real.log x ≤ 400*t by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤400),show Real.sqrt 400 = 20 by norm_num] at h
    exact h
  have h2 : (Real.log x)^2 ≤ (400*t)^2 := pow_le_pow_left₀ hl (by linarith) 2
  have hc : 0 ≤ C*Real.exp (2*balance 2) := mul_nonneg C_pos.le (Real.exp_pos _).le
  have h3 := (total_crude hx hP t).trans (mul_le_mul_of_nonneg_left h2 hc)
  have h4 := mul_le_mul ((min_le_right (1:ℝ) _).trans (div_le_div_of_nonneg_right h1 ht'.le))
    h3 (total_nn _ _ _) (by positivity)
  refine h4.trans ?_
  have he : t * Real.sqrt t ≤ t^(19/10:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht']
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 3200000)))
  exact le_of_eq (by field_simp;ring)

theorem large (hx : 3 ≤ x) (hP : P ⊆ window x) (ht : 1 ≤ t) :
    atten x t * total x P t ≤ major * t^(19/10:ℝ) := by
  have hh : 0 ≤ t^(19/10:ℝ) := Real.rpow_nonneg (by linarith) _
  have hp := C_pos
  rcases le_total t (Real.log x/400) with h|h
  · exact (total_low hx hP ht h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hh)
  exact (total_high hx hP ht h).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) hh)
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

def tiny (x : ℕ) (u : ℝ) (q : ℕ) := Real.log q ≤ u^2 * Real.log x

def factor (x : ℕ) (u : ℝ) (q : ℕ) := if tiny x u q then u else 1

def bump (x : ℕ) (u t : ℝ) (q : ℕ) :=
  min 4 (2*t*Real.log q/Real.log x/factor x u q)

structure Range (x : ℕ) (u t : ℝ) : Prop where
  hx : 3 ≤ x
  hp : 0 < u
  hu : u ≤ 1
  ht : 1 ≤ t
  htiny : t*u ≤ 1
  hl : 1 ≤ u^2*Real.log x

lemma Range.log (h : Range x u t) : 0 < Real.log x :=
  Real.log_pos (Nat.one_lt_cast.mpr (by linarith [h.hx]))

lemma Range.large (h : Range x u t) : 1 ≤ Real.log x := by
  have hh : u^2 ≤ 1 := by nlinarith [h.hu,h.hp]
  exact h.hl.trans (mul_le_of_le_one_left h.log.le hh)

lemma Range.pos (h : Range x u t) : 0 < t := by linarith [h.ht]

lemma factor_spec (h : Range x u t) (q : ℕ) : 0 < factor x u q ∧ factor x u q ≤ 1 := by
  rw [factor]
  split
  · exact ⟨h.hp,h.hu⟩
  exact ⟨zero_lt_one,le_rfl⟩

lemma bounded_bump (h : Range x u t) : bounded (bump x u t) := by
  intro q hq
  have hf := (factor_spec h q).1
  have ht := h.pos
  have hl := h.log
  have hq' := Real.log_natCast_nonneg q
  exact ⟨le_min (by norm_num) (by positivity),min_le_left _ _⟩

lemma bump_le (h : Range x u t) (q : ℕ) :
    bump x u t q / q ≤
      2*t/Real.log x * (Real.log q/q) +
      if tiny x u q then 2*t/(u*Real.log x) * (Real.log q/q) else 0 := by
  refine (div_le_div_of_nonneg_right (min_le_right (4:ℝ) _) (Nat.cast_nonneg q)).trans ?_
  have hq := Real.log_natCast_nonneg q
  have ht := h.pos
  have hl := h.log
  rw [factor]
  split
  · refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [add_zero,div_one]
  exact le_of_eq (by ring)
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

lemma harmonic_bump (h : Range x u t) :
    TwinNair.harmonic (bump x u t) x ≤ 44*t := by
  have hp := h.hp
  have hl := h.log
  have ht := h.pos
  have h0 : ∀ q ∈ x.primesLE, Nat.Prime q ∧ 0 < Real.log q ∧ Real.log q ≤ Real.log x := by
    intro q hq
    obtain ⟨hu,hq⟩ := Nat.mem_primesLE.mp hq
    exact ⟨hq,Real.log_pos (Nat.one_lt_cast.mpr hq.one_lt),
      Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hu)⟩
  have h1 := ShiftedPrimeBrun.weighted_window le_rfl hl.le h0
  have h2 := ShiftedPrimeBrun.weighted_window le_rfl
    (show 0 ≤ u^2 * Real.log x by positivity) (s:=x.primesLE.filter (tiny x u))
    (fun q hq => by
      obtain ⟨hq,hb⟩ := mem_filter.mp hq
      exact ⟨(h0 q hq).1,(h0 q hq).2.1,hb⟩)
  refine le_trans (sum_le_sum fun q _ => bump_le h q) ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum]
  have h3 : 2*t/Real.log x * (Real.log x-0+10) ≤ 22*t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    nlinarith [h.large]
  have h4 : 2*t/(u*Real.log x) * (u^2*Real.log x-0+10) ≤ 22*t*u := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h.hl ht.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*t/Real.log x))
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*t/(u*Real.log x)))).trans
      (by nlinarith [h.hu])

theorem bump_sum (h : Range x u t) :
    (Real.log x)^2/x * (∑ p ∈ window x, W (bump x u t) (p+2)) ≤ C*Real.exp (44*t) := by
  have hl := h.log
  have hx := h.hx
  have h1 := mul_le_mul_of_nonneg_left (majorant h.hx (bounded_bump h))
    (by positivity : 0 ≤ (Real.log x)^2/x)
  refine h1.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (harmonic_bump h)) C_pos.le))
  field_simp
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

lemma log_le (hx : 3 ≤ x) (hp : p ∈ window x) (hq : q ∈ (p+2).primeFactors) :
    Real.log q ≤ 2*Real.log x := by
  have hv := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hh := Nat.le_of_dvd (by omega : 0 < p+2) (Nat.dvd_of_mem_primeFactors hq)
  have hq0 := (Nat.prime_of_mem_primeFactors hq).pos
  rw [show (2:ℝ)*Real.log x = Real.log (x^2:ℕ) by rw [Nat.cast_pow,Real.log_pow];norm_num]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (by nlinarith))

lemma small_log_atom (h : Range x u t) (hp : p ∈ window x) (hq : q ∈ (p+2).primeFactors) :
    2 * Real.log q / Real.log x ≤ factor x u q * bump x u t q := by
  have hl := h.log
  have he := (factor_spec h q).1
  have hu := h.hu
  have hv := h.hp
  rw [bump,mul_min_of_nonneg _ _ he.le]
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hl,factor]
    split
    · rename_i hs
      unfold tiny at hs
      nlinarith [mul_le_mul_of_nonneg_right (show u^2 ≤ u by nlinarith) hl.le]
    linarith [log_le h.hx hp hq]
  rw [mul_div_cancel₀ _ he.ne']
  exact div_le_div_of_nonneg_right (by nlinarith [Real.log_natCast_nonneg q,h.ht]) hl.le

lemma small_wave_atom (h : Range x u t) (hp : p ∈ window x) (hq : q ∈ (p+2).primeFactors)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    wave (s/Real.log x) q ≤ min 1 s * (factor x u q * bump x u t q) := by
  have hl := h.log
  have hq' := Real.log_natCast_nonneg q
  have hh := wave_linear (div_nonneg hs hl.le) q
  rcases le_total s 1 with h1 | h1
  · rw [min_eq_right h1]
    refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (small_log_atom h hp hq) hs))
    ring
  rw [min_eq_left h1,one_mul,bump,mul_min_of_nonneg _ _ (factor_spec h q).1.le]
  refine le_min ?_ ?_
  · rw [factor]
    split
    · rename_i ht
      unfold tiny at ht
      refine hh.trans ?_
      have hu := h.hp
      have hv : s*u ≤ 1 := (mul_le_mul_of_nonneg_right hst hu.le).trans h.htiny
      rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hl]
      linarith [mul_le_mul_of_nonneg_left ht hs,
        mul_le_mul_of_nonneg_right hv (mul_nonneg hu.le hl.le),mul_nonneg hu.le hl.le]
    linarith [wave_two (s/Real.log x) q]
  rw [mul_div_cancel₀ _ (factor_spec h q).1.ne']
  refine hh.trans ?_
  rw [←mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hq') hl.le
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}

def removed (x : ℕ) (u : ℝ) (p : ℕ) := ∃ q ∈ (p+2).primeFactors, tiny x u q

def base (x : ℕ) (q : ℕ) := 2 * Real.log q / Real.log x

lemma product_factor (h : Range x u t) (hr : removed x u p) :
    W (factor x u) (p+2) ≤ u := by
  obtain ⟨q,hq,hq'⟩ := hr
  unfold W
  refine (prod_le_prod_of_subset_of_le_one (singleton_subset_iff.mpr hq)
    (fun q _ => (factor_spec h q).1.le) (fun q _ _ => (factor_spec h q).2)).trans_eq ?_
  rw [prod_singleton,factor,if_pos hq']

lemma base_nn (x q : ℕ) : 0 ≤ base x q :=
  div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    (Real.log_natCast_nonneg _)

lemma base_bump (h : Range x u t) (hp : p ∈ window x) (hr : removed x u p) :
    W (base x) (p+2) ≤ u * W (bump x u t) (p+2) := by
  have hs := prod_le_prod (s:=(p+2).primeFactors) (f:=base x) (fun q _ => base_nn x q)
    (fun q hq => small_log_atom h hp hq)
  rw [prod_mul_distrib] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (product_factor h hr) (W_nn (bounded_bump h) _))

lemma wave_bump (h : Range x u t) (hp : p ∈ window x) (hr : removed x u p)
    (hc : 3 ≤ (p+2).primeFactors.card) (hs : 0 ≤ s) (hst : s ≤ t) :
    W (wave (s/Real.log x)) (p+2) ≤ (min 1 s)^3*u * W (bump x u t) (p+2) := by
  have hh := prod_le_prod (s:=(p+2).primeFactors) (f:=wave (s/Real.log x))
    (fun q _ => wave_nn _ _) (fun q hq => small_wave_atom h hp hq hs hst)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const,← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_of_le_one (le_min zero_le_one hs) (min_le_left _ _) hc)
      (product_factor h hr) (prod_nonneg fun q _ => (factor_spec h q).1.le)
      (pow_nonneg (le_min zero_le_one hs) _)) (W_nn (bounded_bump h) _))
end
end TwinWave

namespace TwinWave
open Filter Finset TwinNair
open TwinCenter (primeRecip balance reciprocal_bound)
open TwinBilinear (window log_nat)
open scoped Topology Classical
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b : ℝ}
variable {P : Finset ℕ}

lemma bump_transfer {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Range x u t)
    (hP : P ⊆ window x) (hf : ∀ p ∈ P, f p ≤ c * W (bump x u t) (p+2)) :
    (Real.log x)^2/x * (∑ p ∈ P, f p) ≤ c * (C*Real.exp (44*t)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bump_sum h) hc)
  conv_rhs => rw [mul_left_comm c]; arg 2; rw [mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum hf).trans
    (sum_le_sum_of_subset_of_nonneg hP
      (fun _ _ _ => mul_nonneg hc (W_nn (bounded_bump h) _)))) (by positivity)

theorem base_total (h : Range x u t) (hP : P ⊆ window x)
    (hr : ∀ p ∈ P, removed x u p) :
    (Real.log x)^2/x * (∑ p ∈ P, W (base x) (p+2)) ≤ u * (C*Real.exp (44*t)) :=
  bump_transfer h.hp.le h hP fun _ hp => base_bump h (hP hp) (hr _ hp)

theorem small (h : Range x u t) (hP : P ⊆ window x)
    (hr : ∀ p ∈ P, removed x u p) (hc : ∀ p ∈ P, 3 ≤ (p+2).primeFactors.card)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    atten x s * total x P s ≤ s^3 * (u * (C*Real.exp (44*t))) := by
  have ht := h.hp
  refine le_trans (mul_le_of_le_one_left (total_nn x P s) (min_le_left _ _)) ?_
  rw [← mul_assoc]
  refine bump_transfer (by positivity) h hP (fun p hp => ?_)
  exact (wave_bump h (hP hp) (hr p hp) (hc p hp) hs hst).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_min zero_le_one hs) (min_le_right _ _) 3) ht.le)
      (W_nn (bounded_bump h) _))

theorem eventual_range (ht : 1 ≤ t) (hp : 0 < u) (hu : u ≤ 1) (htu : t*u ≤ 1) :
    ∀ᶠ x : ℕ in atTop, Range x u t := by
  filter_upwards [eventually_ge_atTop 3,log_nat.eventually (eventually_ge_atTop (1/u^2))]
    with x hx hl
  exact ⟨hx,hp,hu,ht,htu,by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp hl⟩
end
end TwinWave
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap cap_pos below_cap)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinCenter (unit unit_pow unit_top log_3x)

def edge (x : ℕ) := Real.log x / 2 - unit x

lemma edge_le (x : ℕ) : edge x ≤ Real.log x := by
  have hu := Real.log_natCast_nonneg x
  have hh : 0 ≤ unit x := by unfold unit;positivity
  unfold edge
  linarith

theorem edge_ratio : Tendsto (fun x => edge x / Real.log x) atTop (𝓝 (1/2)) := by
  have h := (tendsto_pow_atTop (α:=ℝ) (by decide : 399 ≠ 0)).comp unit_top
  have h' := (tendsto_const_nhds (x:=(1:ℝ)/2) (f:=atTop (α:=ℕ))).sub
    (tendsto_inv_atTop_zero.comp h)
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [unit_top.eventually_gt_atTop 0] with x hx
  change 1/2-((unit x)^399)⁻¹ = edge x / Real.log x
  rw [edge,← unit_pow x,pow_succ]
  field_simp
end
end TwinDual
end

section
namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (window log_nat)
open TwinDual (edge edge_ratio edge_le)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}
open MeasureTheory (volume)

lemma ramp_cont (u : ℝ) : Continuous (fun t : ℝ => max (t-u) 0) :=
  (continuous_id.sub continuous_const).max continuous_const

lemma ramp_int (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, max (s-u) 0) = (max (t-u) 0)^2/2 := by
  have zero {v : ℝ} (hv : 0 ≤ v) (he : v ≤ u) :
      (∫ s in (0:ℝ)..v, max (s-u) 0) = 0 := by
    have h : Set.EqOn (fun s : ℝ => max (s-u) 0) (fun _ => 0) (Set.uIcc 0 v) := by
      rw [Set.uIcc_of_le hv]
      exact fun s hs => max_eq_right (sub_nonpos.mpr (hs.2.trans he))
    rw [intervalIntegral.integral_congr h]
    simp
  rcases le_total t u with h|h
  · rw [zero ht h,max_eq_right (sub_nonpos.mpr h)]
    norm_num
  have eq : Set.EqOn (fun s : ℝ => max (s-u) 0) (fun s => s-u) (Set.uIcc u t) := by
    rw [Set.uIcc_of_le h]
    exact fun s hs => max_eq_left (sub_nonneg.mpr hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((ramp_cont u).intervalIntegrable 0 u) ((ramp_cont u).intervalIntegrable u t),
    zero hu le_rfl,intervalIntegral.integral_congr eq,
    intervalIntegral.integral_sub (f:=fun s : ℝ => s) (g:=fun _ => u) (continuous_id.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul,
    max_eq_left (sub_nonneg.mpr h)]
  ring

def Q (m : ℕ) (t : ℝ) := ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t-Real.log d) 0)^2
end
end TwinQuadratic

namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (window log_nat)
open TwinDual (edge edge_ratio edge_le)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}
open MeasureTheory (volume)

lemma abs_int {f : ℝ → ℝ} (hst : s ≤ t) {B : ℝ}
    (h : ∀ y ∈ Set.Icc s t, |f y| ≤ B) :
    |∫ u in s..t, f u| ≤ B * (t-s) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=f) (a:=s) (b:=t) (C:=B) (fun y hy => by
      rw [Real.norm_eq_abs]
      exact h y (Set.uIcc_of_le hst ▸ Set.uIoc_subset_uIcc hy))
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at he
end
end TwinQuadratic
end

section
namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (window log_nat)
open TwinDual (edge edge_ratio edge_le)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}

def shape : List ℝ → ℝ → ℝ
  | [], t => (max t 0)^2
  | a::as, t => shape as t - shape as (t-a)

def center (m : ℕ) := Q m (Real.log m / 2)
end
end TwinQuadratic

namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (window log_nat)
open TwinDual (edge edge_ratio edge_le)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}

lemma parts (t : ℝ) : max t 0 ^2 + max (-t) 0 ^2 = t^2 := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring

lemma two_flip (a b t : ℝ) :
    shape [a,b] t + shape [a,b] (a+b-t) = 2*a*b := by
  simp only [shape]
  rw [show a+b-t-b = -(t-a) by ring,show a+b-t-a = -(t-b) by ring,
    show -(t-b)-b = -t by ring,show a+b-t = -(t-a-b) by ring]
  linear_combination parts t - parts (t-a) - parts (t-b) + parts (t-a-b)
end
end TwinQuadratic

namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (window log_nat)
open TwinDual (edge edge_ratio edge_le)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}

lemma two_left {a b t : ℝ} (hta : t ≤ a) (htb : t ≤ b) (hb : 0 ≤ b) :
    shape [a,b] t = max t 0 ^2 := by
  simp only [shape, max_eq_right (sub_nonpos.mpr hta),max_eq_right (sub_nonpos.mpr htb),
    max_eq_right (show t-a-b ≤ 0 by linarith)]
  ring
end
end TwinQuadratic

namespace TwinQuadratic
open Filter Finset ArithmeticFunction
open TwinBilinear (window log_nat)
open TwinDual (edge edge_ratio edge_le)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x n p m q r k : ℕ} {s t u v w : ℝ}

lemma max_integral (t : ℝ) : max t 0 ^2 = 2 * ∫ u in (0:ℝ)..t, max u 0 := by
  rcases le_total 0 t with ht|ht
  · have h := ramp_int (show (0:ℝ) ≤ 0 from le_rfl) ht
    simp only [sub_zero] at h
    linarith
  have h : Set.EqOn (fun u : ℝ => max u 0) (fun _ => 0) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_ge ht]
    exact fun u hu => max_eq_right hu.2
  rw [intervalIntegral.integral_congr h,max_eq_right ht]
  simp

lemma max_deriv (t : ℝ) : HasDerivAt (shape []) (2*max t 0) t := by
  have h : Continuous (fun u : ℝ => max u 0) := continuous_id.max continuous_const
  have ht : shape [] = fun t : ℝ => 2 * ∫ u in (0:ℝ)..t, max u 0 :=
    funext fun t => by rw [shape];exact max_integral t
  rw [ht]
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_mul 2

def slope : List ℝ → ℝ → ℝ
  | [], t => max t 0
  | a::as, t => slope as t - slope as (t-a)

lemma shape_deriv (l : List ℝ) (t : ℝ) :
    HasDerivAt (shape l) (2*slope l t) t := by
  induction l generalizing t with
  | nil => exact max_deriv t
  | cons a l ih =>
    have h : HasDerivAt (fun y => shape l (y-a)) (2*slope l (t-a)) t := by
      simpa only [Function.comp_def,mul_one] using
        (ih (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
    have e : shape (a::l) = fun u => shape l u - shape l (u-a) :=
      funext fun u => by rw [shape]
    rw [e,slope,mul_sub]
    exact (ih t).sub h
end
end TwinQuadratic
end

section
namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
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

lemma M_one (f : ℝ → ℝ) (t : ℝ) : M 1 f t = f t := by simp [M]

lemma M_sub (m : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    M m (fun y => f y - g y) t = M m f t - M m g t := by
  simp only [M,mul_sub,sum_sub_distrib]

lemma M_mul (m : ℕ) (f : ℝ → ℝ) (t c : ℝ) :
    M m (fun y => c*f y) t = c*M m f t := by
  rw [M,M,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma M_translate (m : ℕ) (f : ℝ → ℝ) (t u : ℝ) :
    M m (fun y => f (y-u)) t = M m f (t-u) := by
  exact sum_congr rfl fun _ _ => by dsimp; rw [sub_right_comm]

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
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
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

lemma M_empty (f : ℝ → ℝ) (t : ℝ) :
    M (value ∅) f t = f t := by rw [value,prod_empty,M_one]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def tone (s a : ℝ) (t : ℝ) := Real.cos (2*s*t+a)

lemma tone_diff (s a b : ℝ) : (fun y => tone s a y - tone s a (y-b)) =
    (fun y => (-2 * Real.sin (s*b))*tone s (a-s*b-Real.pi/2) y) := by
  funext y
  simp only [tone,Real.cos_sub_cos]
  rw [show (2*s*y+a-(2*s*(y-b)+a))/2=s*b by ring,
    show 2*s*y+(a-s*b-Real.pi/2)=(2*s*y+a+(2*s*(y-b)+a))/2-Real.pi/2 by ring,
    Real.cos_sub_pi_div_two]
  ring

lemma M_tone_diff (m : ℕ) (s a b t : ℝ) :
    M m (tone s a) t - M m (tone s a) (t-b) =
    (-2 * Real.sin (s*b))*M m (tone s (a-s*b-Real.pi/2)) t := by
  rw [← M_translate,← M_sub,tone_diff,M_mul]

lemma tone_bound (h : Primes A) (s t a : ℝ) :
    |M (value A) (tone s a) t| ≤ ∏ q ∈ A, wave s q := by
  induction A using Finset.induction_on generalizing a with
  | empty =>
    rw [prod_empty,M_empty]
    exact Real.abs_cos_le_one _
  | @insert p A hp ih =>
    rw [prod_insert hp,M_insert h hp,M_tone_diff,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num :
      (0:ℝ) < 2),← show wave s p = 2 * |Real.sin (s * Real.log p)| from rfl]
    exact mul_le_mul_of_nonneg_left (ih h.tail _) (wave_nn _ _)

theorem M_tone (hm : 0 < m) (s t a : ℝ) :
    |M m (tone s a) t| ≤ W (wave s) m := by
  rw [M_rad hm]
  exact tone_bound (prime_set m) _ _ _

theorem M_gap (hm : 0 < m) (hs : 0 ≤ s) (hw : 0 ≤ w) (t : ℝ) :
    |M m (tone s 0) t - M m (tone s 0) (t-w)| ≤
      2*min 1 (s*w) * W (wave s) m := by
  rw [M_tone_diff,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.abs_sin_le_abs (x:=s*w)
  rw [abs_of_nonneg (mul_nonneg hs hw)] at h
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_min (Real.abs_sin_le_one _) h) (by norm_num))
    (M_tone hm _ _ _) (abs_nonneg _) (by positivity)
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def poly (L y : ℝ) := y^4 + 2*L*y^3 + L^2*y^2

def gap (L w y : ℝ) := poly L y - poly L (y-w)

lemma M_single (h : Primes {r}) (f : ℝ → ℝ) (t : ℝ) :
    M (value {r}) f t = f t - f (t-Real.log r) := by
  have e := M_insert (A:=∅) (p:=r) h (notMem_empty _) f t
  rw [M_empty,M_empty] at e
  exact e

lemma gap_three (h : Primes A) (hc : A.card = 3) (L w t : ℝ) :
    M (value A) (gap L w) t = 24*w*(∏ q ∈ A, Real.log q) := by
  obtain ⟨p,q,r,hp,hpr,hqr,rfl⟩ := card_eq_three.mp hc
  have h0 : p ∉ ({q,r}:Finset ℕ) := by simp [hp,hpr]
  have h1 : q ∉ ({r}:Finset ℕ) := by simp [hqr]
  simp only [prod_insert h0,prod_insert h1,prod_singleton,
    M_insert h h0,M_insert h.tail h1,M_single h.tail.tail]
  unfold gap poly
  ring

lemma gap_high (h : Primes A) (hc : 3 ≤ A.card) (L w t : ℝ) :
    M (value A) (gap L w) t =
      if A.card = 3 then 24*w*(∏ q ∈ A, Real.log q) else 0 := by
  induction A using Finset.induction_on generalizing t with
  | empty => simp at hc
  | @insert p A hp ih =>
    by_cases he : (insert p A).card = 3
    · rw [if_pos he]
      exact gap_three h he _ _ _
    rw [if_neg he,M_insert h hp]
    rw [card_insert_of_notMem hp] at he hc
    have h3 : 3 ≤ A.card := by omega
    rw [ih h.tail h3,ih h.tail h3,sub_self]

theorem M_poly (hm : 0 < m) (hc : 3 ≤ m.primeFactors.card)
    (hx : 0 < Real.log x) (hw : 0 ≤ w) (t : ℝ) :
    |M m (gap (Real.log x) w) t| ≤ 3*w*(Real.log x)^3 * W (base x) m := by
  rw [M_rad hm,gap_high (prime_set m) hc]
  split
  · rename_i he
    have h1 : 0 ≤ ∏ q ∈ m.primeFactors, Real.log q :=
      prod_nonneg fun _ _ => Real.log_natCast_nonneg _
    rw [abs_of_nonneg (by positivity),W]
    unfold base
    rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_const,he]
    exact le_of_eq (by field_simp;ring)
  rw [abs_zero]
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => base_nn x _)
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

lemma b4 (x : ℝ) : bernoulliFun 4 x = x^4 - 2*x^3 + x^2 - 1/30 := by
  simp [bernoulliFun,Polynomial.bernoulli_def,sum_range_succ,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),bernoulli'_four,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1),bernoulli'_three]
  norm_num [show Nat.choose 4 2 = 6 by decide]
  ring

def B (L y : ℝ) := bernoulliFun 4 |y/L|

lemma cubic_identity (hL : 0 < L) (y : ℝ) :
    4*L * (max y 0)^3 = poly L y + L^4*((-1/30)-B L y) := by
  rw [poly,B,b4]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg (div_nonneg h hL.le),max_eq_left h]
    field_simp
    ring
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hL.le),max_eq_right h]
  field_simp
  ring

lemma smooth_identity (hL : 0 < L) (w y : ℝ) :
    4*L*((max y 0)^3 - (max (y-w) 0)^3) =
      gap L w y - L^4*(B L y - B L (y-w)) := by
  rw [mul_sub,cubic_identity hL,cubic_identity hL,gap]
  ring
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def freq (k : ℕ) := Real.pi * (k:ℝ)

def coef (k : ℕ) := (-3/Real.pi^4) * (1/(k:ℝ)^4)

lemma series (hL : 0 < L) (hy : |y| ≤ L) :
    HasSum (fun k : ℕ => coef k * tone (freq k / L) 0 y) (B L y) := by
  have hx : |y/L| ∈ Set.Icc (0:ℝ) 1 :=
    ⟨abs_nonneg _,by rw [abs_div,abs_of_pos hL];exact (div_le_one hL).mpr hy⟩
  have h1 := (hasSum_one_div_nat_pow_mul_cos (k:=2) (by decide) hx).mul_left
    (-3/Real.pi^4)
  have hb : -3/Real.pi^4 *
      ((-1:ℝ)^(2+1) * (2*Real.pi)^(2*2)/2/(Nat.factorial (2*2):ℝ)*B L y) = B L y := by
    have hp := Real.pi_pos
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [← hb]
  refine h1.congr_fun fun k => ?_
  rw [coef,tone,freq,add_zero,mul_assoc]
  congr 2
  rw [show 2 * (Real.pi * k / L) * y = 2 * Real.pi * k * (y/L) by ring]
  rcases le_total 0 (y/L) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,mul_neg,Real.cos_neg]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

lemma range_log {d : ℕ} (h : d ∈ m.divisors) (ht : t ≤ L) (hm : Real.log m ≤ L+t) :
    |t-Real.log d| ≤ L := by
  have hd := Real.log_natCast_nonneg d
  have hd0 := Nat.pos_of_mem_divisors h
  have h' := Real.log_le_log (Nat.cast_pos.mpr hd0)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
      (Nat.mem_divisors.mp h).1))
  rw [abs_le]
  constructor <;> linarith

lemma M_series (hL : 0 < L) (ht : t ≤ L) (hm : Real.log m ≤ L+t) :
    HasSum (fun k : ℕ => coef k * M m (tone (freq k/L) 0) t) (M m (B L) t) := by
  have hh := hasSum_sum (s:=m.divisors)
    (f:=fun d (k : ℕ) => (μ d:ℝ) * (coef k * tone (freq k/L) 0 (t-Real.log d)))
    (a:=fun d => (μ d:ℝ) * B L (t-Real.log d))
    (fun d hd => (series hL (range_log hd ht hm)).mul_left _)
  refine hh.congr_fun fun k => ?_
  rw [M,mul_sum]
  exact sum_congr rfl fun d hd => mul_left_comm ..

def ramp (w y : ℝ) := (max y 0)^3-(max (y-w) 0)^3

def smooth (m : ℕ) (t w : ℝ) := M m (ramp w) t / (3*w)

lemma smooth_eq (m : ℕ) (hL : 0 < L) (hw : 0 < w) (t : ℝ) :
    smooth m t w / L^2 = M m (gap L w) t / (12*w*L^3) +
      (-L/(12*w)) * (M m (B L) t - M m (B L) (t-w)) := by
  have hh : 4*L*M m (ramp w) t = M m (gap L w) t -
      L^4 * (M m (B L) t - M m (B L) (t-w)) := by
    rw [← M_mul,← M_translate,← M_sub,← M_mul,← M_sub]
    exact congrArg (fun f => M m f t) (funext (smooth_identity hL w))
  rw [smooth]
  field_simp
  linarith
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def width (x : ℕ) := Real.sqrt (Real.log x)

lemma width_pos (hx : 3 ≤ x) : 0 < width x :=
  Real.sqrt_pos.2 (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))

lemma width_sq (x : ℕ) : width x ^2 = Real.log x :=
  Real.sq_sqrt (Real.log_natCast_nonneg x)

lemma freq_pos (hk : 0 < k) : 0 < freq k := mul_pos Real.pi_pos (Nat.cast_pos.mpr hk)

lemma freq_large (hk : 0 < k) : 1 ≤ freq k :=
  one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
    (Nat.one_le_cast.mpr hk)

lemma atten_eq (hx : 3 ≤ x) (ht : 0 < t) :
    min 1 (t / Real.log x * width x) =
      (t / Real.log x * width x) * atten x t := by
  have hw := width_pos hx
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have h1 := div_pos ht hl
  change _ = _ * min 1 (width x / t)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ t/Real.log x*width x),mul_one,
    show t/Real.log x * width x * (width x/t) = 1 by
      rw [← width_sq x];field_simp,min_comm]

lemma coeff_bound (hx : 3 ≤ x) (hk : 0 < k) :
    |-(Real.log x)/(12*width x)| * |coef k| *
      (2*min 1 (freq k/Real.log x * width x)) ≤ atten x (freq k)/k^3 := by
  have hw := width_pos hx
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hp := Real.pi_pos
  have hf := freq_pos hk
  rw [atten_eq hx hf,abs_div,abs_neg,abs_of_pos hl,abs_of_pos (by positivity : 0 < 12*width x),
    coef,abs_mul,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_pos (by positivity : 0 < Real.pi^4),abs_of_pos (by positivity : 0 < 1/(k:ℝ)^4)]
  have he : 1 ≤ 2*Real.pi^3 := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hat := atten_nn x hf.le
  unfold freq at *
  field_simp
  linarith [mul_le_mul_of_nonneg_right he hat]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

def point (x m : ℕ) (t : ℝ) :=
  M m (gap (Real.log x) (width x)) t / (12*width x*(Real.log x)^3)

def term (x m : ℕ) (t : ℝ) (k : ℕ) :=
  (-(Real.log x)/(12*width x)) *
    (coef k * M m (tone (freq k/Real.log x) 0) t -
     coef k * M m (tone (freq k/Real.log x) 0) (t-width x))

def Valid (x m : ℕ) (t : ℝ) : Prop := t ≤ Real.log x ∧ Real.log m ≤ Real.log x+(t-width x)

theorem term_sum (hx : 3 ≤ x) (hv : Valid x m t) :
    HasSum (term x m t) (smooth m t (width x)/(Real.log x)^2 - point x m t) := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hw := width_pos hx
  have h1 := M_series hl hv.1 (hv.2.trans (by linarith))
  have h2 := M_series hl (by linarith [hv.1] : t-width x ≤ Real.log x) hv.2
  rw [smooth_eq m hl hw,point,add_sub_cancel_left]
  exact (h1.sub h2).mul_left _

lemma point_bound (hx : 3 ≤ x) (hm : 0 < m) (hc : 3 ≤ m.primeFactors.card) (t : ℝ) :
    |point x m t| ≤ W (base x) m := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hw := width_pos hx
  have hh := M_poly hm hc hl hw.le t
  rw [point,abs_div,abs_of_pos (by positivity : 0 < 12*width x*(Real.log x)^3),
    div_le_iff₀ (by positivity)]
  have he : 0 ≤ W (base x) m := prod_nonneg fun _ _ => base_nn x _
  exact hh.trans (by linarith [mul_nonneg (mul_nonneg hw.le (pow_nonneg hl.le 3)) he])

lemma term_zero (x m : ℕ) (t : ℝ) : term x m t 0 = 0 := by simp [term,coef]

lemma term_bound (hx : 3 ≤ x) (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    |term x m t k| ≤ atten x (freq k)/(k:ℝ)^3 * W (wave (freq k/Real.log x)) m := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hw := width_pos hx
  have hs := div_nonneg (freq_pos hk).le hl.le
  have h1 := M_gap hm hs hw.le t
  rw [term,← mul_sub,abs_mul,abs_mul,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ |-(Real.log x)/(12*width x)| * |coef k|)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_bound hx hk) (TwinNair.W_nn (wave_bounded _) _)
end
end TwinSmooth
end

section
namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
variable {P : Finset ℕ}

def block (x : ℕ) (P : Finset ℕ) (t : ℝ) (k : ℕ) :=
  (Real.log x)^2 / x * ∑ p ∈ P, |term x (p+2) t k|

def remain (x : ℕ) (P : Finset ℕ) (t : ℝ) :=
  (Real.log x)^2 / x * ∑ p ∈ P,
    |smooth (p+2) t (width x)/(Real.log x)^2 - point x (p+2) t|

lemma block_zero (x : ℕ) (P : Finset ℕ) (t : ℝ) : block x P t 0 = 0 := by
  simp [block,term_zero]

theorem block_bound (hx : 3 ≤ x) (P : Finset ℕ) (t : ℝ) (hk : 0 < k) :
    block x P t k ≤ atten x (freq k)*total x P (freq k) / (k:ℝ)^3 := by
  have h := sum_le_sum (s:=P) fun p _ =>
    term_bound hx (show 0 < p+2 by omega) hk t
  rw [←mul_sum] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Real.log x)^2/x)).trans_eq ?_
  rw [total]
  ring

def seriesBound (k : ℕ) :=
  major * Real.pi ^ (19/10:ℝ) * (1/(k:ℝ)^(11/10:ℝ))

theorem block_large (hx : 3 ≤ x) (hP : P ⊆ window x) (t : ℝ) (k : ℕ) :
    block x P t k ≤ seriesBound k := by
  rcases k.eq_zero_or_pos with h|h
  · rw [h,block_zero,seriesBound]
    exact mul_nonneg (mul_nonneg major_pos.le (Real.rpow_nonneg Real.pi_pos.le _))
      (by positivity)
  refine (block_bound hx P t h).trans ((div_le_div_of_nonneg_right
    (large hx hP (freq_large h)) (by positivity : 0 ≤ (k:ℝ)^3)).trans_eq ?_)
  have hv : (0:ℝ) < k := Nat.cast_pos.mpr h
  rw [seriesBound,freq,Real.mul_rpow Real.pi_pos.le hv.le]
  rw [show (k:ℝ)^3 = (k:ℝ)^(19/10:ℝ)*(k:ℝ)^(11/10:ℝ) by
    rw [← Real.rpow_add hv,show (19/10:ℝ)+11/10=3 by norm_num,Real.rpow_ofNat]]
  field_simp
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

lemma seriesSummable : Summable seriesBound := by
  exact (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 11/10)).mul_left _

lemma series_nn (k : ℕ) : 0 ≤ seriesBound k :=
  mul_nonneg (mul_nonneg major_pos.le (Real.rpow_nonneg Real.pi_pos.le _))
    (by positivity)

theorem tail {ε : ℝ} (he : 0 < ε) : ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, K ≤ N →
    (∑ k ∈ Ico K N, seriesBound k) ≤ ε := by
  have h := Metric.tendsto_nhds.1 seriesSummable.hasSum.tendsto_sum_nat ε he
  obtain ⟨K,hK,hpos⟩ := (h.and (eventually_ge_atTop 1)).exists
  refine ⟨K,hpos,fun N hN => ?_⟩
  have hh := seriesSummable.sum_le_tsum (range N) (fun k _ => series_nn k)
  rw [Real.dist_eq,abs_lt] at hK
  rw [← sum_range_add_sum_Ico _ hN] at hh
  linarith
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
variable {P : Finset ℕ} {K J N : ℕ} {T ε : ℝ}

lemma remain_bound (hx : 3 ≤ x) (hP : ∀ p ∈ P, Valid x (p+2) t)
    (hb : ∀ᶠ N : ℕ in atTop, ∑ k ∈ range N, block x P t k ≤ ε) : remain x P t ≤ ε := by
  have ht := tendsto_finsetSum (f:=fun p (N : ℕ) =>
      |∑ k ∈ range N, term x (p+2) t k|)
    (a:=fun p => |smooth (p+2) t (width x)/(Real.log x)^2-point x (p+2) t|) P
    (fun p hp => (term_sum hx (hP p hp)).tendsto_sum_nat.abs)
  apply le_of_tendsto (ht.const_mul ((Real.log x)^2 / x))
  filter_upwards [hb] with N hN
  simp only [block] at hN
  rw [← mul_sum,sum_comm] at hN
  exact le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _) (by positivity)) hN

def cost (T : ℝ) := Real.pi^3 * (TwinNair.C * Real.exp (44*T))

lemma cost_pos (T : ℝ) : 0 < cost T := by
  have hp := TwinNair.C_pos
  unfold cost
  positivity

lemma block_small (h : TwinWave.Range x u T) (hP : P ⊆ window x)
    (hr : ∀ p ∈ P, removed x u p) (hc : ∀ p ∈ P, 3 ≤ (p+2).primeFactors.card)
    (hk : freq k ≤ T) (t : ℝ) : block x P t k ≤ u*cost T := by
  have hp := h.hp
  rcases k.eq_zero_or_pos with h0|h0
  · rw [h0,block_zero]
    exact mul_nonneg hp.le (cost_pos T).le
  refine (block_bound h.hx P t h0).trans ((div_le_div_of_nonneg_right
    (small h hP hr hc (freq_pos h0).le hk) (by positivity : 0 ≤ (k:ℝ)^3)).trans_eq ?_)
  rw [cost,freq]
  field_simp
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
variable {P : Finset ℕ} {K J N : ℕ} {T ε : ℝ}

def good (x : ℕ) (P : Finset ℕ) (t u : ℝ) :=
   P ⊆ window x ∧ (∀ p ∈ P, Valid x (p+2) t) ∧
   (∀ p ∈ P, removed x u p) ∧ (∀ p ∈ P, 3 ≤ (p+2).primeFactors.card)

lemma tail_bound (h : TwinWave.Range x u (freq K)) (hg : good x P t u)
    (he : ∀ N : ℕ, K ≤ N → (∑ k ∈ Ico K N, seriesBound k) ≤ ε) :
    remain x P t ≤ K*(u*cost (freq K)) + ε := by
  apply remain_bound h.hx hg.2.1
  filter_upwards [eventually_ge_atTop K] with N hN
  rw [← sum_range_add_sum_Ico _ hN]
  refine add_le_add ?_ ((sum_le_sum fun k _ => block_large h.hx hg.1 t k).trans (he N hN))
  have h1 := sum_le_card_nsmul (range K) (fun k => block x P t k) (u * cost (freq K))
    (fun k hk => block_small h hg.1 hg.2.2.1 hg.2.2.2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hk).le) Real.pi_pos.le) t)
  rwa [card_range,nsmul_eq_mul] at h1

def scaled (x : ℕ) (P : Finset ℕ) (t : ℝ) :=
  (Real.log x)^2 / x * ∑ p ∈ P, |smooth (p+2) t (width x)/(Real.log x)^2|

lemma scaled_le (h : TwinWave.Range x u T) (hg : good x P t u) :
    scaled x P t ≤ remain x P t + u*(TwinNair.C*Real.exp (44*T)) := by
  refine le_trans ?_ (add_le_add le_rfl (base_total h hg.1 hg.2.2.1))
  rw [scaled,remain,← mul_add,←sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
  have hn := point_bound h.hx (show 0 < p+2 by omega) (hg.2.2.2 _ hp) t
  have he := abs_sub_le (smooth (p+2) t (width x)/(Real.log x)^2) (point x (p+2) t) 0
  simp only [sub_zero] at he
  exact he.trans (add_le_add le_rfl hn)

lemma scaled_cost (h : TwinWave.Range x u (freq K)) (hg : good x P t u)
    (he : ∀ N : ℕ, K ≤ N → (∑ k ∈ Ico K N, seriesBound k) ≤ ε) :
    scaled x P t ≤ ε + u*(K*cost (freq K) + TwinNair.C*Real.exp (44*freq K)) := by
  refine (scaled_le h hg).trans ?_
  linarith only [tail_bound h hg he]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

lemma pos_integral (t : ℝ) :
    (∫ y in (0:ℝ)..t, max y 0 ^2) = (max t 0)^3/3 := by
  rcases le_total 0 t with ht|ht
  · have h : Set.EqOn (fun y : ℝ => max y 0 ^2) (fun y => y^2) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      intro y hy
      exact congrArg (·^2) (max_eq_left hy.1)
    rw [intervalIntegral.integral_congr h,integral_pow,max_eq_left ht]
    norm_num
  have h : Set.EqOn (fun y : ℝ => max y 0 ^2) (fun _ => 0) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_ge ht]
    intro y hy
    simp [max_eq_right hy.2]
  rw [intervalIntegral.integral_congr h,max_eq_right ht]
  simp

lemma two_ends (a b : ℝ) :
    (∫ y in a..b, max y 0 ^2) = ((max b 0)^3-(max a 0)^3)/3 := by
  have hc : Continuous (fun y : ℝ => max y 0 ^2) :=
    (continuous_id.max continuous_const).pow 2
  have h := intervalIntegral.integral_add_adjacent_intervals («μ» := MeasureTheory.volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  rw [pos_integral,pos_integral] at h
  linarith

theorem smooth_average (m : ℕ) (t w : ℝ) :
    smooth m t w = (∫ y in (t-w)..t, Q m y) / w := by
  rw [smooth,M,div_mul_eq_div_div,sum_div]
  unfold Q
  rw [intervalIntegral.integral_finsetSum
    (f:=fun d y => (μ d:ℝ)*max (y-Real.log d) 0 ^2)
    (fun d _ => (continuous_const.mul ((TwinQuadratic.ramp_cont _).pow 2)).intervalIntegrable _ _)]
  refine congrArg (· / w) (sum_congr rfl fun d hd => ?_)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ => max y 0 ^2) (Real.log d), two_ends,
    sub_right_comm t w (Real.log d),ramp]
  ring

lemma Q_cont (m : ℕ) : Continuous (Q m) := by
  unfold Q
  fun_prop
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
open TwinQuadratic (shape slope shape_deriv two_left two_flip abs_int)

lemma pair_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ shape [a,b] t := by
  have hm : Monotone (shape [a,b]) := by
    apply monotone_of_hasDerivAt_nonneg (f':=fun t => 2*slope [a,b] t) (shape_deriv _)
    intro y
    change 0 ≤ 2*slope [a,b] y
    refine mul_nonneg (by norm_num) ?_
    simp only [TwinQuadratic.slope,max_def]
    grind
  have he := two_left (a:=a) (b:=b) (t:=min 0 t) ((min_le_left _ _).trans ha)
    ((min_le_left _ _).trans hb) hb
  rw [max_eq_right (min_le_left 0 t),zero_pow (by decide : 2 ≠ 0)] at he
  exact he.ge.trans (hm (min_le_right _ _))

lemma pair_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    |shape [a,b] t| ≤ 2*a*b := by
  rw [abs_of_nonneg (pair_nonneg ha hb _),←two_flip a b t]
  exact le_add_of_nonneg_right (pair_nonneg ha hb _)

lemma Q_pair (hm : 0 < m) (hc : m.primeFactors.card = 2) (t : ℝ) :
    |Q m t| ≤ 2 * ∏ q ∈ m.primeFactors, Real.log q := by
  change |M m (fun y => (max y 0)^2) t| ≤ _
  rw [M_rad hm]
  have hs := prime_set m
  generalize m.primeFactors = A at *
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hn : p ∉ ({q}:Finset ℕ) := by simpa using hpq
  rw [M_insert hs hn,M_single hs.tail,M_single hs.tail,prod_insert hn,prod_singleton,←mul_assoc]
  simpa only [shape] using pair_bound (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg q) t

lemma smooth_pair (hm : 0 < m) (hc : m.primeFactors.card = 2)
    (hx : 3 ≤ x) (t : ℝ) :
    |smooth m t (width x) / (Real.log x)^2| ≤ W (base x) m := by
  have hw := width_pos hx
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hz := abs_int (f:=Q m) (sub_le_self t hw.le) (fun s _ => Q_pair hm hc s)
  rw [smooth_average,abs_div,abs_div,abs_of_pos hw,abs_of_pos (by positivity :
    0 < (Real.log x)^2),div_le_iff₀ (by positivity),div_le_iff₀ hw]
  have he : W (base x) m = 4*(∏ q ∈ m.primeFactors, Real.log q)/(Real.log x)^2 := by
    unfold W base
    rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_const,hc]
    norm_num
  rw [he,div_mul_cancel₀ _ (by positivity)]
  have hn : 0 ≤ ∏ q ∈ m.primeFactors, Real.log q :=
    prod_nonneg fun _ _ => Real.log_natCast_nonneg _
  linarith [mul_nonneg hn hw.le]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}

lemma single_shape (ha : 0 ≤ a) (hL : 0 ≤ L) (ht : t ≤ L) :
    |max t 0 ^2 - max (t-a) 0 ^2| ≤ 2 * a * L := by
  have h1 := max_le_max (sub_le_self t ha) (le_refl (0:ℝ))
  have h2 : max t 0 - max (t-a) 0 ≤ a := by
    simp only [max_def];grind
  have h3 : max t 0 ≤ L := max_le ht hL
  have h4 : 0 ≤ max (t-a) 0 := le_max_right _ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
  nlinarith [mul_le_mul h2 (by linarith : max t 0 + max (t-a) 0 ≤ 2*L)
    (by linarith) ha]

lemma Q_single (hm : 0 < m) (hc : m.primeFactors.card = 1) (ht : t ≤ Real.log x) :
    |Q m t| ≤ W (base x) m * (Real.log x)^2 := by
  change |M m (fun y => (max y 0)^2) t| ≤ _
  rw [M_rad hm]
  have hs := prime_set m
  unfold W
  generalize m.primeFactors = A at *
  obtain ⟨p,rfl⟩ := card_eq_one.mp hc
  rw [M_single hs,prod_singleton,base]
  have hh := single_shape (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg x) ht
  refine hh.trans_eq ?_
  by_cases hl : Real.log x = 0
  · rw [hl];ring
  field_simp

theorem smooth_low (hm : 1 < m) (hc : m.primeFactors.card < 3) (hx : 3 ≤ x)
    (ht : t ≤ Real.log x) :
    |smooth m t (width x)/(Real.log x)^2| ≤ W (base x) m := by
  have hm' : 0 < m := by omega
  have hq := Nat.minFac_prime (by omega : m ≠ 1)
  have h0 : 0 < m.primeFactors.card :=
    card_pos.mpr ⟨_,Nat.mem_primeFactors.mpr ⟨hq,Nat.minFac_dvd _,hm'.ne'⟩⟩
  rcases (show m.primeFactors.card=1 ∨ m.primeFactors.card=2 by omega) with h|h
  · have hw := width_pos hx
    have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    have he := TwinQuadratic.abs_int (f:=Q m) (sub_le_self t hw.le)
      (fun s hs => Q_single hm' h (hs.2.trans ht))
    rw [smooth_average,abs_div,abs_div,abs_of_pos hw,abs_of_pos (by positivity :
      0 < (Real.log x)^2),div_le_iff₀ (by positivity),div_le_iff₀ hw]
    rwa [sub_sub_cancel] at he
  exact smooth_pair hm' h hx t
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
variable {P : Finset ℕ} {K J N : ℕ} {T ε : ℝ}

def fee (K : ℕ) := K*cost (freq K) + 2*(TwinNair.C*Real.exp (44*freq K))

lemma fee_pos (K : ℕ) : 0 < fee K := by
  have hv := TwinNair.C_pos
  have hw := cost_pos (freq K)
  unfold fee
  positivity

lemma scaled_split (x : ℕ) (P : Finset ℕ) (t : ℝ) :
    scaled x P t = scaled x (P.filter fun p => 3 ≤ (p+2).primeFactors.card) t +
      scaled x (P.filter fun p => (p+2).primeFactors.card < 3) t := by
  unfold scaled
  rw [←mul_add]
  congr 1
  simpa only [not_le] using (sum_filter_add_sum_filter_not P
    (fun p => 3 ≤ (p+2).primeFactors.card)
    (fun p => |smooth (p+2) t (width x)/(Real.log x)^2|)).symm

theorem small_all (h : TwinWave.Range x u (freq K)) (hP : P ⊆ window x)
    (hr : ∀ p ∈ P, removed x u p) (hv : ∀ p ∈ P, Valid x (p+2) t)
    (he : ∀ N : ℕ, K ≤ N → (∑ k ∈ Ico K N, seriesBound k) ≤ ε) :
    scaled x P t ≤ ε + u*fee K := by
  let Q := P.filter (fun p => 3 ≤ (p+2).primeFactors.card)
  let R := P.filter (fun p => (p+2).primeFactors.card < 3)
  have hg : good x Q t u :=
    ⟨fun p hp => hP (mem_filter.mp hp).1,
      fun p hp => hv p (mem_filter.mp hp).1,fun p hp => hr p (mem_filter.mp hp).1,
      fun p hp => (mem_filter.mp hp).2⟩
  have h1 := scaled_cost h hg he
  have h2 : scaled x R t ≤ u*(TwinNair.C*Real.exp (44*freq K)) := by
    refine le_trans ?_ (base_total (P:=R) h (fun _ hp => hP (mem_filter.mp hp).1)
      (fun _ hp => hr _ (mem_filter.mp hp).1))
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
    exact smooth_low (by omega) (mem_filter.mp hp).2 h.hx (hv _ (mem_filter.mp hp).1).1
  rw [scaled_split]
  change scaled x Q t + scaled x R t ≤ _
  unfold fee
  linarith only [h1,h2]
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
variable {P : Finset ℕ} {K J N : ℕ} {T ε : ℝ}
open TwinDual (edge edge_le edge_ratio)

lemma width_top : Tendsto width atTop atTop := Real.tendsto_sqrt_atTop.comp log_nat

lemma width_ratio : Tendsto (fun x : ℕ => width x/Real.log x) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp width_top).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hw := width_pos hx
  change (width x)⁻¹ = _
  rw [←width_sq x]
  field_simp

lemma left_ratio :
    Tendsto (fun x : ℕ => (edge x-width x)/Real.log x) atTop (𝓝 (1/2)) := by
  simpa only [sub_div,sub_zero] using edge_ratio.sub width_ratio

lemma left_top : Tendsto (fun x : ℕ => edge x-width x) atTop atTop := by
  have h := left_ratio.pos_mul_atTop (by norm_num : (0:ℝ)<1/2) log_nat
  refine h.congr' ?_
  filter_upwards [log_nat.eventually_gt_atTop 0] with x hx
  exact div_mul_cancel₀ _ (ne_of_gt hx)

lemma valid_soon : ∀ᶠ x : ℕ in atTop, ∀ p ∈ window x, Valid x (p+2) (edge x) := by
  filter_upwards [eventually_ge_atTop 3,left_top.eventually_ge_atTop 2] with x hx hh
  intro p hp
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have ht : p+2 ≤ 3*x := by omega
  exact ⟨edge_le x,(Real.log_le_log (by positivity) (Nat.cast_le.mpr ht)).trans
    ((TwinCenter.log_3x (by omega : 0<x)).trans (add_le_add le_rfl hh))⟩

theorem scaled_small (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Set.Ioc (0:ℝ) b,
      ∀ᶠ x : ℕ in atTop, ∀ P ⊆ window x, (∀ p ∈ P, removed x u p) →
        scaled x P (edge x) ≤ ε := by
  obtain ⟨K,hK,h⟩ := tail (by positivity : 0 < ε/2)
  have hv := fee_pos K
  have hf := freq_pos hK
  refine ⟨min 1 (min (1/freq K) ((ε/2)/fee K)),by positivity,?_⟩
  intro u hu
  obtain ⟨hp,hb⟩ := hu
  obtain ⟨hu,hb⟩ := le_min_iff.mp hb
  obtain ⟨h1,h2⟩ := le_min_iff.mp hb
  have ht : freq K*u ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ hf).mp h1
  filter_upwards [eventual_range (freq_large hK) hp hu ht,valid_soon] with x hx hvalid
  intro P hP hr
  exact (small_all hx hP hr (fun _ hp => hvalid _ (hP hp)) h).trans
    (by linarith [(le_div_iff₀ hv).mp h2])
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction TwinWave
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
variable {P : Finset ℕ} {K J N : ℕ} {T ε : ℝ}
open TwinDual (edge edge_le edge_ratio)

lemma log_window (hx : 3 ≤ x) (hp : p ∈ window x) : Real.log p ≤ 2 * Real.log x := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have he := (mem_Ioc.mp hi).2
  have hh := hp.pos
  rw [show (2:ℝ)*Real.log x = Real.log (x^2:ℕ) by rw [Nat.cast_pow,Real.log_pow];norm_num]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (by nlinarith))

lemma scaled_cancel (hx : 3 ≤ x) (P : Finset ℕ) (t : ℝ) :
    scaled x P t = (∑ p ∈ P, |smooth (p+2) t (width x)|)/x := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  unfold scaled
  simp only [abs_div, abs_of_nonneg (sq_nonneg (Real.log x))]
  rw [← sum_div]
  field_simp

theorem discarded_small (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Set.Ioc (0:ℝ) b,
      ∀ᶠ x : ℕ in atTop, ∀ P ⊆ window x, (∀ p ∈ P, removed x u p) →
        (∑ p ∈ P, Real.log p * |smooth (p+2) (edge x) (width x)|) ≤
          ε * (x * Real.log x) := by
  obtain ⟨b,hb,h⟩ := scaled_small (by positivity : 0 < ε/2)
  refine ⟨b,hb,fun u hu => ?_⟩
  filter_upwards [h u hu,eventually_ge_atTop 3] with x hv hx
  intro P hP hr
  have h1 := hv P hP hr
  rw [scaled_cancel hx,div_le_iff₀ (by positivity)] at h1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 2*Real.log x)).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (log_window hx (hP hp)) (abs_nonneg _)
end
end TwinSmooth
end

section
namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinWave hiding mass
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
open TwinQuadratic (abs_int center)
open TwinDual (edge edge_ratio edge_le)
open TwinCenter (sfWindow unit unit_top window_data)
open MeasureTheory (volume)
variable {c ε : ℝ} {P : Finset ℕ}

def totalMass (x : ℕ) := ∑ p ∈ window x, Real.log p * smooth (p+2) (edge x) (width x)
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinWave hiding mass
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
open TwinQuadratic (abs_int center)
open TwinDual (edge edge_ratio edge_le)
open TwinCenter (sfWindow unit unit_top window_data)
open MeasureTheory (volume)
variable {c ε : ℝ} {P : Finset ℕ}
open TwinCenter (floorExp floorExp_bounds log_shift)
variable {J K : ℕ}

def inBand (x : ℕ) (t : ℝ) := Real.log x/2 - 2*width x ≤ t ∧ t ≤ Real.log x/2 + 2*width x

lemma unit_le_width (hn : 100 ≤ unit x) : unit x ≤ width x := by
  have hh := pow_le_pow_right₀ (show 1 ≤ unit x by linarith) (show 2 ≤ (400:ℕ) by decide)
  rw [TwinCenter.unit_pow] at hh
  exact Real.le_sqrt_of_sq_le hh

lemma band_members (hx : 3 ≤ x) (hn : 100 ≤ unit x) (hp : p ∈ sfWindow x)
    (hy : y ∈ Set.Icc (edge x-width x) (edge x)) :
    0 ≤ y ∧ y ≤ Real.log (p+2:ℕ)/2 ∧ inBand x y ∧
      inBand x (Real.log (p+2:ℕ)/2) := by
  obtain ⟨h1,h2⟩ := log_shift (by omega) hp
  have hh := unit_le_width hn
  have h3 : 100*width x ≤ Real.log x := by nlinarith [width_sq x]
  obtain ⟨h4,h5⟩ := hy
  unfold edge at h4 h5
  unfold inBand
  constructor
  · linarith
  exact ⟨by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinWave hiding mass
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
open TwinQuadratic (abs_int center)
open TwinDual (edge edge_ratio edge_le)
open TwinCenter (sfWindow unit unit_top window_data)
open MeasureTheory (volume)
variable {c ε : ℝ} {P : Finset ℕ}

lemma crude_Q (hm : 0 < m) (ht : t ≤ Real.log x) :
    |Q m t| ≤ (2:ℝ)^m.primeFactors.card * (Real.log x)^2 := by
  change |M m (fun y => (max y 0)^2) t| ≤ _
  rw [M_rad hm,M]
  have hs : Squarefree (value m.primeFactors) := TwinUpper.squarefree_prod_primes (prime_set m)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((Real.log x)^2) ?_).trans_eq ?_
  · intro d hd
    rw [abs_mul,abs_of_nonneg (sq_nonneg (max (t-Real.log d) 0))]
    have h1 : max (t-Real.log d) 0 ≤ Real.log x :=
      max_le ((sub_le_self _ (Real.log_natCast_nonneg _)).trans ht) (Real.log_natCast_nonneg _)
    exact (mul_le_of_le_one_left (sq_nonneg _) (TwinCenter.abs_mu_le d)).trans
      (pow_le_pow_left₀ (le_max_right _ _) h1 2)
  rw [nsmul_eq_mul,TwinCenter.sf_card hs,value,Nat.primeFactors_prod_primeFactors]
  push_cast
  rfl

lemma crude_smooth (hx : 3 ≤ x) (hm : 0 < m) :
    |smooth m (edge x) (width x)| ≤ (2:ℝ)^m.primeFactors.card * (Real.log x)^2 := by
  have hw := width_pos hx
  have he := abs_int (f:=Q m) (sub_le_self (edge x) hw.le)
    (fun y hy => crude_Q hm (hy.2.trans (edge_le x)))
  rw [smooth_average,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  rwa [sub_sub_cancel] at he

lemma rough_card (hx : 3 ≤ x) (hu : 0 < u) (hp : p ∈ window x)
    (hr : ¬removed x u p) : ((p+2).primeFactors.card:ℝ) ≤ 2/u^2 := by
  have hl : 0 < Real.log x := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have h0 : ∀ q ∈ (p+2).primeFactors, u^2*Real.log x ≤ Real.log q :=
    fun q hq => le_of_not_ge fun h => hr ⟨q,hq,h⟩
  have h1 := (sum_le_sum h0).trans (TwinCenter.log_rad (by omega : 0 < p+2))
  have he := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have ht : Real.log (p+2:ℕ) ≤ 2 * Real.log x := by
    rw [show (2:ℝ)*Real.log x = Real.log (x^2:ℕ) by rw [Nat.cast_pow,Real.log_pow];norm_num]
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (by nlinarith))
  rw [sum_const,nsmul_eq_mul,←mul_assoc] at h1
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_iff_left₀ hl).mp (h1.trans ht)
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinWave hiding mass
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
open TwinQuadratic (abs_int center)
open TwinDual (edge edge_ratio edge_le)
open TwinCenter (sfWindow unit unit_top window_data)
open MeasureTheory (volume)
variable {c ε : ℝ} {P : Finset ℕ}

def repeatSet (x : ℕ) (u : ℝ) := (window x).filter fun p =>
  ¬removed x u p ∧ ¬Squarefree (p+2)

def zFloor (x : ℕ) (u : ℝ) := TwinCenter.floorExp (u^2*Real.log x)

lemma zFloor_pos (x : ℕ) (u : ℝ) : 1 ≤ zFloor x u :=
  TwinSelberg.cap_pos (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg x))

lemma repeat_count (hx : 3 ≤ x) (hp : 0 < u) (hb : u ≤ 1) :
    ((repeatSet x u).card:ℝ) ≤ 3*x/zFloor x u := by
  let z := zFloor x u
  have hz : 1 ≤ z := zFloor_pos x u
  have hu : z ≤ x := TwinSelberg.cap_le (r:=u^2) (by nlinarith) (by omega)
  let R := fun q => (range (3*x).succ).filter fun v => v ≠ 0 ∧ q^2 ∣ v
  let P := Ioc z (3*x)
  have ht : (repeatSet x u).card ≤ (P.biUnion R).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p+2)
    · intro p hp
      obtain ⟨hp,hr,hn⟩ := mem_filter.mp hp
      have h2 := (mem_Ioc.mp (mem_filter.mp hp).1).2
      rw [Nat.squarefree_iff_prime_squarefree] at hn
      push Not at hn
      obtain ⟨q,hq,hdiv⟩ := hn
      have hd := (dvd_mul_right q q).trans hdiv
      have hl : z < q := by
        by_contra! hqz
        apply hr
        refine ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩,?_⟩
        exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hq.pos)).mpr
          ((Nat.cast_le.mpr hqz).trans (Nat.floor_le (Real.exp_pos _).le))
      have ha := Nat.le_of_dvd (by omega : 0 < p+2) hd
      change p+2 ∈ P.biUnion R
      exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hl,by omega⟩,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by omega,by rw [pow_two];exact hdiv⟩⟩
    intro p hp q hq he
    exact Nat.add_right_cancel he
  apply (Nat.cast_le.mpr (ht.trans (card_biUnion_le (s:=P) (t:=R)))).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ q ∈ P, ((↑(3*x:ℕ):ℝ)*(1/(q:ℝ)^2)) := by
      refine sum_le_sum fun q _ => ?_
      unfold R
      rw [Nat.card_multiples',mul_one_div]
      rw [←Nat.cast_pow]
      exact Nat.cast_div_le
    _ = (↑(3*x:ℕ):ℝ)*∑ q ∈ P, 1/(q:ℝ)^2 := by rw [mul_sum]
    _ ≤ _ := by
      have h := (TwinChen.square_sum z (3*x) hz (by omega)).trans (sub_le_self _ (by positivity))
      push_cast
      rw [div_eq_mul_one_div (3*(x:ℝ))]
      exact mul_le_mul_of_nonneg_left h (by positivity)

lemma zFloor_size (hu : 0 < u) :
    ∀ᶠ x : ℕ in atTop, Real.log x ^ 3 ≤ 2*zFloor x u := by
  filter_upwards [M511.ev 3 1 (u^2) (by norm_num) (by positivity),eventually_ge_atTop 3]
    with x hh hx
  have h1 : Real.log x ^ (3:ℕ) ≤ (x:ℝ)^(u^2:ℝ) := by simpa using hh
  rw [Real.rpow_def_of_pos (by positivity),mul_comm (Real.log x)] at h1
  have h2 : Real.log x ^ 3 ≤ zFloor x u + (1:ℝ) := h1.trans (Nat.lt_floor_add_one _).le
  have h3 : (1:ℝ) ≤ zFloor x u := Nat.one_le_cast.mpr (zFloor_pos x u)
  linarith
end
end TwinSmooth

namespace TwinSmooth
open Filter Finset ArithmeticFunction
open TwinWave hiding mass
open TwinNair (W value value_pos)
open TwinBilinear (window log_nat)
open TwinQuadratic (Q)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x p q r k n m j : ℕ} {s t u v w y a b L : ℝ}
variable {A : Finset ℕ} {f g : ℝ → ℝ}
open TwinQuadratic (abs_int center)
open TwinDual (edge edge_ratio edge_le)
open TwinCenter (sfWindow unit unit_top window_data)
open MeasureTheory (volume)
variable {c ε : ℝ} {P : Finset ℕ}

def smoothAbs (p x : ℕ) := Real.log p * |smooth (p+2) (edge x) (width x)|

lemma repeat_bound {K : ℕ} (hx : 3 ≤ x) (hp : 0 < u) (hb : u ≤ 1)
    (hK : 2/u^2 ≤ K) (hz : Real.log x ^ 3 ≤ 2*zFloor x u) :
    ∑ p ∈ repeatSet x u, smoothAbs p x ≤ 12 * (2:ℝ)^K * x := by
  have h1 : ∀ p ∈ repeatSet x u, smoothAbs p x ≤ 4*(2:ℝ)^K*zFloor x u := by
    intro p h
    obtain ⟨hw,hr,_⟩ := mem_filter.mp h
    have hc : (p+2).primeFactors.card ≤ K :=
      Nat.cast_le.mp ((rough_card hx hp hw hr).trans hK)
    have hd := (crude_smooth hx (show 0 < p+2 by omega)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc) (sq_nonneg _))
    refine (mul_le_mul (log_window hx hw) hd (abs_nonneg _) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)^K)]
  have he := sum_le_card_nsmul _ _ _ h1
  rw [nsmul_eq_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (repeat_count hx hp hb)
    (by positivity : 0 ≤ 4*(2:ℝ)^K*zFloor x u)).trans_eq ?_)
  have hv : 0 < zFloor x u := zFloor_pos x u
  field_simp
  norm_num

theorem repeat_small (hp : 0 < u) (hb : u ≤ 1) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
    ∑ p ∈ repeatSet x u, smoothAbs p x ≤ ε * (x*Real.log x) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/u^2)
  filter_upwards [zFloor_size hp,log_nat.eventually_ge_atTop (12*(2:ℝ)^K/ε),
    eventually_ge_atTop 3] with x hz hl hx
  refine (repeat_bound hx hp hb hK.le hz).trans ?_
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl)
    (Nat.cast_nonneg x)).trans_eq ?_
  ring
end
end TwinSmooth
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinSelberg (cap below_cap cap_pos)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinBilinear (window)
variable {p q : ℕ}
open TwinSelberg (scale)

def localCandidates (x : ℕ) := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
end
end TwinBuchstab
end

section
namespace TwinElementary
open Finset Filter MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Classical
open TwinBilinear (window log_nat)
open TwinCenter (sfWindow unit unit_top window_data abs_mu_le sf_card)
open TwinQuadratic (center Q abs_int)
open TwinSmooth (smooth totalMass width width_pos width_ratio width_sq band_members)
open TwinDual (edge edge_le)
open TwinWave (removed tiny)
open TwinNair (W W_nn bounded majorant)
noncomputable section
variable {p q x m n d j : ℕ} {s t u v w ε : ℝ} {P : Finset ℕ}

def clearSet (x : ℕ) (u : ℝ) := (window x).filter fun p => ¬removed x u p

def clearWeight (x : ℕ) (u : ℝ) (q : ℕ) : ℝ := if tiny x u q then 0 else 2

def factorCost (p : ℕ) := (2:ℝ)^(p+2).primeFactors.card

def price (u : ℝ) := TwinNair.C * Real.exp (4/u^2)

lemma price_pos (u : ℝ) : 0 < price u := mul_pos TwinNair.C_pos (Real.exp_pos _)

lemma admissible (x : ℕ) (u : ℝ) : bounded (clearWeight x u) := by
  intro q _
  unfold clearWeight
  split <;> norm_num

lemma harmonic_bound (hx : 10 ≤ Real.log x) (hu : 0 < u) :
    TwinNair.harmonic (clearWeight x u) x ≤ 4/u^2 := by
  have hl : 0 < Real.log x := by linarith
  have h0 : ∀ q ∈ x.primesLE, Nat.Prime q ∧ 0 < Real.log q ∧ Real.log q ≤ Real.log x := by
    intro q hq
    obtain ⟨ha,hq⟩ := Nat.mem_primesLE.mp hq
    exact ⟨hq,Real.log_pos (Nat.one_lt_cast.mpr hq.one_lt),
      Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr ha)⟩
  have h1 := ShiftedPrimeBrun.weighted_window le_rfl hl.le h0
  have h2 := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 2/(u^2*Real.log x))
  rw [mul_sum,sub_zero] at h2
  refine (sum_le_sum ?_).trans (h2.trans ?_)
  · intro q hq
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold clearWeight
    split
    · have h := (h0 q hq).2.1
      positivity
    next h =>
      have hh : u^2*Real.log x ≤ Real.log q := le_of_not_ge h
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg u)]

lemma clear_value (hp : p ∈ clearSet x u) : W (clearWeight x u) (p+2) = factorCost p := by
  have h := (mem_filter.mp hp).2
  unfold W factorCost
  refine (prod_congr rfl (g:=fun _ => (2:ℝ)) ?_).trans (prod_const _)
  exact fun q hq => if_neg (fun ht => h ⟨q,hq,ht⟩)

lemma weighted (hx : 3 ≤ x) (hl : 10 ≤ Real.log x) (hu : 0 < u) :
    (∑ p ∈ clearSet x u, factorCost p) ≤ price u * x / (Real.log x)^2 := by
  have ha := admissible x u
  have h := majorant hx ha
  have he := sum_congr rfl (fun p hp => (clear_value (x:=x) (u:=u) (p:=p) hp).symm)
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => W_nn ha _)).trans
    (h.trans ?_)
  have hc := TwinNair.C_pos
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (harmonic_bound hl hu))
    (by positivity : 0 ≤ TwinNair.C*x/(Real.log x)^2)).trans_eq ?_
  unfold price
  ring
end
end TwinElementary

namespace TwinElementary
open Finset Filter MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Classical
open TwinBilinear (window log_nat)
open TwinCenter (sfWindow unit unit_top window_data abs_mu_le sf_card)
open TwinQuadratic (center Q abs_int)
open TwinSmooth (smooth totalMass width width_pos width_ratio width_sq band_members)
open TwinDual (edge edge_le)
open TwinWave (removed tiny)
open TwinNair (W W_nn bounded majorant)
noncomputable section
variable {p q x m n d j : ℕ} {s t u v w ε : ℝ} {P : Finset ℕ}

lemma tenth_candidate (hx : 0 < x) :
    TwinBuchstab.localCandidates x ⊆ clearSet x (1/4) := by
  intro p hp
  obtain ⟨hi,ht⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  obtain ⟨hp,hd⟩ := decide_eq_true_eq.mp ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hp⟩,?_⟩
  rintro ⟨q,hq,hb⟩
  obtain ⟨hq,hdq,_⟩ := Nat.mem_primeFactors.mp hq
  have hq0 := hq.pos
  have h10 : q^10 ≤ x := by
    rw [←Nat.cast_le (α:=ℝ),←Real.log_le_log_iff (by positivity) (by positivity),
      Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    unfold tiny at hb
    linarith only [hb,Real.log_natCast_nonneg x]
  have h1 := Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) q
  exact hd ⟨q,by omega⟩ hq.two_le (h10.trans (by omega)) hdq

theorem candidate_cost :
    ∀ᶠ x : ℕ in atTop,
      (TwinBuchstab.localCandidates x).card * (Real.log x)^3 ≤ price (1/4) * (x*Real.log x) := by
  filter_upwards [eventually_ge_atTop 3,log_nat.eventually_ge_atTop 10] with x hx hl
  have hl0 : 0 < Real.log x := by linarith
  have hp : ((TwinBuchstab.localCandidates x).card:ℝ) ≤ ∑ p ∈ clearSet x (1/4), factorCost p := by
    refine le_trans (Nat.cast_le.mpr (card_le_card (tenth_candidate (by omega : 0 < x)))) ?_
    have h : (∑ _p ∈ clearSet x (1/4), (1:ℝ)) ≤ ∑ p ∈ clearSet x (1/4), factorCost p :=
      sum_le_sum (fun p _ => one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    simpa using h
  refine (mul_le_mul_of_nonneg_right (hp.trans (weighted hx hl (by norm_num)))
    (pow_nonneg hl0.le 3)).trans_eq ?_
  field_simp
end
end TwinElementary

namespace TwinElementary
open Finset Filter MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Classical
open TwinBilinear (window log_nat)
open TwinCenter (sfWindow unit unit_top window_data abs_mu_le sf_card)
open TwinQuadratic (center Q abs_int)
open TwinSmooth (smooth totalMass width width_pos width_ratio width_sq band_members)
open TwinDual (edge edge_le)
open TwinWave (removed tiny)
open TwinNair (W W_nn bounded majorant)
noncomputable section
variable {p q x m n d j : ℕ} {s t u v w ε : ℝ} {P : Finset ℕ}

lemma shift_one (hs : Squarefree m) (ht : t ≤ Real.log x) (hv : v ≤ Real.log x) :
    |Q m t - Q m v| ≤ (2:ℝ)^m.primeFactors.card * (2*Real.log x * |t-v|) := by
  rw [Q,Q,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2*Real.log x * |t-v|) ?_).trans_eq ?_
  · intro d _
    have h0 := Real.log_natCast_nonneg d
    have hl := Real.log_natCast_nonneg x
    have h : |max (t-Real.log d) 0 + max (v-Real.log d) 0| ≤ 2*Real.log x := by
      rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)),two_mul]
      exact add_le_add (max_le ((sub_le_self _ h0).trans ht) hl)
        (max_le ((sub_le_self _ h0).trans hv) hl)
    have hd := abs_max_sub_max_le_abs (t-Real.log d) (v-Real.log d) 0
    rw [sub_sub_sub_cancel_right] at hd
    rw [←mul_sub,abs_mul,sq_sub_sq,abs_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_mu_le d)).trans
      (mul_le_mul h hd (abs_nonneg _) (by positivity))
  rw [nsmul_eq_mul,sf_card hs,Nat.cast_pow,Nat.cast_ofNat]

lemma smooth_compare (hx : 3 ≤ x) (hn : 100 ≤ unit x) (hp : p ∈ sfWindow x) :
    |smooth (p+2) (edge x) (width x) - center (p+2)| ≤
      factorCost p * (8*Real.log x * width x) := by
  have hw := width_pos hx
  have hlog := Real.log_natCast_nonneg x
  have hs := (window_data hp).2.2.2
  let v := Real.log (p+2:ℕ)/2
  have hv : v ≤ Real.log x := by
    have hu := (window_data hp).2.1
    have h1 := Real.log_le_log (by positivity : 0 < ((p+2:ℕ):ℝ))
      (Nat.cast_le (α:=ℝ) |>.mpr (show p+2 ≤ x^2 by nlinarith))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h1
    unfold v
    linarith only [h1]
  have hh : ∀ t ∈ Set.Icc (edge x-width x) (edge x),
      |Q (p+2) t - center (p+2)| ≤ factorCost p * (8*Real.log x * width x) := by
    intro t ht
    obtain ⟨_,_,⟨h1,h2⟩,h3,h4⟩ := band_members hx hn hp ht
    have h5 : |t-v| ≤ 4*width x := by unfold v; rw [abs_le];constructor <;> linarith
    refine (shift_one hs (ht.2.trans (edge_le x)) hv).trans ?_
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (2:ℝ)^(p+2).primeFactors.card by positivity)
    linarith only [mul_le_mul_of_nonneg_left h5 hlog]
  have he := abs_int (f:=fun y => Q (p+2) y - center (p+2))
    (sub_le_self (edge x) hw.le) hh
  rw [intervalIntegral.integral_sub ((TwinSmooth.Q_cont _).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
    sub_sub_cancel] at he
  rw [TwinSmooth.smooth_average,div_sub' hw.ne',abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact he
end
end TwinElementary

namespace TwinElementary
open Finset Filter MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Classical
open TwinBilinear (window log_nat)
open TwinCenter (sfWindow unit unit_top window_data abs_mu_le sf_card)
open TwinQuadratic (center Q abs_int)
open TwinSmooth (smooth totalMass width width_pos width_ratio width_sq band_members)
open TwinDual (edge edge_le)
open TwinWave (removed tiny)
open TwinNair (W W_nn bounded majorant)
noncomputable section
variable {p q x m n d j : ℕ} {s t u v w ε : ℝ} {P : Finset ℕ}

def clean (x : ℕ) (u : ℝ) := (sfWindow x).filter fun p => ¬removed x u p

def sm (x p : ℕ) := Real.log p * smooth (p+2) (edge x) (width x)

def raw (p : ℕ) := Real.log p * center (p+2)

def exactMass (x : ℕ) (u : ℝ) := ∑ p ∈ clean x u, raw p

lemma stable_bound (hx : 3 ≤ x) (hn : 100 ≤ unit x) (hl : 10 ≤ Real.log x)
    (hu : 0 < u) :
    |(∑ p ∈ clean x u, sm x p) - exactMass x u| ≤
      16 * price u * (width x / Real.log x) * (x * Real.log x) := by
  have hl0 : 0 < Real.log x := by linarith
  have hw := width_pos hx
  have hg : clean x u ⊆ clearSet x u := by
    intro p hp
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hr⟩
  have hf : (∑ p ∈ clean x u, factorCost p) ≤ price u * x / (Real.log x)^2 :=
    (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => by unfold factorCost;positivity)).trans
      (weighted hx hl hu)
  have ha := mul_le_mul_of_nonneg_right hf (show 0 ≤ 16*Real.log x^2*width x by positivity)
  rw [exactMass,←sum_sub_distrib]
  rw [sum_mul] at ha
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (ha.trans_eq ?_))
  · intro p hp
    have h := (mem_filter.mp hp).1
    rw [sm,raw,← mul_sub,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg p)]
    refine (mul_le_mul (TwinSmooth.log_window hx (mem_filter.mp h).1)
      (smooth_compare hx hn h) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  field_simp

theorem stable (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      |(∑ p ∈ clean x u, sm x p) - exactMass x u| ≤ ε * (x*Real.log x) := by
  have h := width_ratio.const_mul (16*price u)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 3,unit_top.eventually_ge_atTop 100,
    log_nat.eventually_ge_atTop 10,h.eventually_le_const he] with x hx hn hl hv
  exact (stable_bound hx hn hl hu).trans
    (mul_le_mul_of_nonneg_right hv (mul_nonneg (Nat.cast_nonneg x) (Real.log_natCast_nonneg x)))
end
end TwinElementary

namespace TwinElementary
open Finset Filter MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Classical
open TwinBilinear (window log_nat)
open TwinCenter (sfWindow unit unit_top window_data abs_mu_le sf_card)
open TwinQuadratic (center Q abs_int)
open TwinSmooth (smooth totalMass width width_pos width_ratio width_sq band_members)
open TwinDual (edge edge_le)
open TwinWave (removed tiny)
open TwinNair (W W_nn bounded majorant)
noncomputable section
variable {p q x m n d j : ℕ} {s t u v w ε : ℝ} {P : Finset ℕ}

lemma split_window (x : ℕ) (u : ℝ) :
    totalMass x = (∑ p ∈ (window x).filter (removed x u), sm x p) +
      (∑ p ∈ clean x u, sm x p) + ∑ p ∈ TwinSmooth.repeatSet x u, sm x p := by
  have h1 : ((clearSet x u).filter fun p => Squarefree (p+2)) = clean x u := by
    ext
    simp only [clearSet,clean,sfWindow,mem_filter]
    tauto
  have h2 : ((clearSet x u).filter fun p => ¬Squarefree (p+2)) = TwinSmooth.repeatSet x u := by
    ext
    simp only [clearSet,TwinSmooth.repeatSet,mem_filter]
    tauto
  rw [←h1,←h2,add_assoc,sum_filter_add_sum_filter_not,clearSet,sum_filter_add_sum_filter_not]
  rfl

lemma sm_abs (p x : ℕ) : sm x p ≤ TwinSmooth.smoothAbs p x :=
  mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_natCast_nonneg p)

theorem clean_bound (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Set.Ioc (0:ℝ) b, ∀ᶠ x : ℕ in atTop,
      totalMass x ≤ exactMass x u + ε * (x*Real.log x) := by
  have hpos : 0 < ε/3 := by positivity
  obtain ⟨b,hb,h⟩ := TwinSmooth.discarded_small hpos
  refine ⟨min b 1,lt_min hb one_pos,fun u hu => ?_⟩
  have hr := TwinSmooth.repeat_small hu.1 (hu.2.trans (min_le_right _ _)) hpos
  filter_upwards [h u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩,hr,stable hu.1 hpos] with x ha hc hd
  have hh : (∑ p ∈ (window x).filter (removed x u), sm x p) ≤ ε/3 * (x*Real.log x) :=
    (sum_le_sum fun p _ => sm_abs p x).trans
      (ha _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
  have h1 : (∑ p ∈ TwinSmooth.repeatSet x u, sm x p) ≤ ε/3 * (x*Real.log x) :=
    (sum_le_sum fun p _ => sm_abs p x).trans hc
  rw [split_window x u]
  linarith only [h1,hh,(abs_le.mp hd).2]

theorem rough_comparison (he : 0 < ε) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ u ∈ Set.Ioc (0:ℝ) b, ∀ᶠ x : ℕ in atTop,
      totalMass x + D * ((TwinBuchstab.localCandidates x).card * (Real.log x)^3) ≤
      exactMass x u + ε * (x*Real.log x) := by
  have hp := price_pos (1/4)
  obtain ⟨b,hb,h⟩ := clean_bound (by positivity : 0 < ε/2)
  refine ⟨b,ε/2/price (1/4),hb,by positivity,fun u hu => ?_⟩
  filter_upwards [h u hu,candidate_cost] with x hc hx
  refine (add_le_add hc (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ ε/2/price (1/4) by positivity))).trans_eq ?_
  rw [← mul_assoc (_ / price _),div_mul_cancel₀ _ hp.ne']
  ring
end
end TwinElementary
end

section
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

lemma clean_eq (x : ℕ) (u : ℝ) :
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    TwinElementary.clean x u = B := by
  dsimp only
  ext p
  simp only [TwinElementary.clean,TwinCenter.sfWindow,TwinBilinear.window,mem_filter,
    TwinWave.removed,TwinWave.tiny,not_exists,not_and,not_le]

theorem comparison_ready : H2 := by
  intro ε he
  obtain ⟨b,D,hb,hD,h⟩ := TwinElementary.rough_comparison he
  refine ⟨b,D,hb,hD,fun u hu => ?_⟩
  filter_upwards [h u hu] with x hx
  rw [TwinElementary.exactMass,clean_eq] at hx
  exact hx
end OMA.R_TwinPrimes_twin_primes_R3_H2_R3
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R3.H2 := OMA.R_TwinPrimes_twin_primes_R3_H2_R3.comparison_ready
