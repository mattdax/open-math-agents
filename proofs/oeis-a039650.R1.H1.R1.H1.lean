import OMAReductions.R_oeis_a039650_R1_H1_R1

-- Step oeis-a039650.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a039650.R1.H1.R1
-- Credit: @mattdax

/-!
A finite list contains all odd starting values that reach a prime congruent
to one modulo four up to 300. To prove this without bounding the starting
value in advance, we check closure under every odd predecessor. A first
arrival time is then bounded by the start, since each earlier step decreases.
-/

namespace OddTotientStarts

open OMA.S_oeis_a039650

-- Credit: @JensFred (#134178), following the earlier A229487 proof by @caa1982 (#74383).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/oeis-a229487.lean#L7-L246 (via LTS Wiki)
-- The inverse totient search and its completeness lemmas through f_pre are
-- adapted from A229487. Only the forward inclusion of each fiber is needed.
def dl (m : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | d, fuel + 1 => if m < d * d then [] else
      (if m % d = 0 then [d, m / d] else []) ++ dl m (d + 1) fuel

theorem dl_mem (m : ℕ) : ∀ fuel a t, a ≤ t → t * t ≤ m → t < a + fuel → m % t = 0 →
    t ∈ dl m a fuel ∧ m / t ∈ dl m a fuel := by
  intro fuel
  induction fuel with
  | zero => intro a t h1 _ h3; omega
  | succ f ih =>
    intro a t h1 h2 h3 h4
    have hle : a * a ≤ t * t := Nat.mul_le_mul h1 h1
    simp only [dl]
    rw [if_neg (by omega)]
    rcases Nat.eq_or_lt_of_le h1 with h5 | h5
    · subst h5
      rw [if_pos h4]
      simp
    · obtain ⟨i1, i2⟩ := ih (a + 1) t (by omega) h2 (by omega) h4
      exact ⟨List.mem_append_right _ i1, List.mem_append_right _ i2⟩

def divL (m : ℕ) : List ℕ := dl m 1 m

theorem divL_mem {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) : d ∈ divL m := by
  obtain ⟨e, he⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  by_cases h : d * d ≤ m
  · have hdl : d ≤ d * d := Nat.le_mul_of_pos_right d hd0
    exact (dl_mem m m 1 d (by omega) h (by omega) (by rw [he]; simp)).1
  · have h2 : e * e ≤ m := by
      by_contra h3
      have : m * m < (d * d) * (e * e) := Nat.mul_lt_mul'' (by omega) (by omega)
      rw [he] at this
      nlinarith
    have hel : e ≤ e * e := Nat.le_mul_of_pos_right e he0
    have h5 := (dl_mem m m 1 e (by omega) h2 (by omega) (by rw [he]; simp)).2
    have h6 : m / e = d := by rw [he, Nat.mul_div_cancel _ he0]
    rw [h6] at h5
    exact h5

-- Reuse the kernel-reducible divisor list for the certificate's primality test.
theorem dl_sound (m : ℕ) : ∀ fuel d t, t ∈ dl m d fuel → t ∣ m := by
  intro fuel
  induction fuel with
  | zero => simp [dl]
  | succ fuel ih =>
    intro d t h
    simp only [dl] at h
    split_ifs at h with hsq hmod
    · simp at h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl) | h
      · exact Nat.dvd_of_mod_eq_zero hmod
      · exact ⟨d, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
      · exact ih _ _ h
    · exact ih _ _ (by simpa using h)

def isP (m : ℕ) : Bool :=
  decide (2 ≤ m) && (divL m).all (fun d => decide (d < 2 ∨ m ≤ d))

theorem isP_iff (m : ℕ) : isP m = true ↔ m.Prime := by
  simp only [isP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, hall⟩
    refine Nat.prime_def_lt'.2 ⟨hm, fun d hd hdm hdiv => ?_⟩
    have := hall d (divL_mem (by omega) hdiv)
    omega
  · intro hm
    refine ⟨hm.two_le, fun d hd => ?_⟩
    rcases hm.eq_one_or_self_of_dvd d (dl_sound m m 1 d hd) with h | h <;> omega


def Q (m : ℕ) : List ℕ := (((divL m).filter (fun d => isP (d + 1))).map (· + 1)).dedup

theorem Q_mem {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hd : q - 1 ∣ m) : q ∈ Q m := by
  unfold Q
  rw [List.mem_dedup, List.mem_map]
  refine ⟨q - 1, ?_, by have := hq.two_le; omega⟩
  rw [List.mem_filter]
  refine ⟨divL_mem hm hd, ?_⟩
  rw [show q - 1 + 1 = q by have := hq.two_le; omega, isP_iff]
  exact hq

theorem Q_prime {m q : ℕ} (h : q ∈ Q m) : q.Prime := by
  unfold Q at h
  rw [List.mem_dedup, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  rw [List.mem_filter] at hd
  exact (isP_iff _).mp hd.2

def loopE (g : ℕ → List ℕ) (q r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | qe, c, fuel + 1 =>
    if r % c = 0 then (g (r / c)).map (qe * ·) ++ loopE g q r (qe * q) (c * q) fuel else []

def srch : List ℕ → ℕ → List ℕ
  | [], r => if r = 1 then [1] else []
  | q :: L, r => srch L r ++ loopE (srch L) q r q (q - 1) r

theorem loopE_mem (g : ℕ → List ℕ) (q r e y : ℕ) (hy : y ∈ g (r / ((q - 1) * q ^ (e - 1))))
    (hd : (q - 1) * q ^ (e - 1) ∣ r) :
    ∀ fuel j, 1 ≤ j → j ≤ e → e < j + fuel →
      q ^ e * y ∈ loopE g q r (q ^ j) ((q - 1) * q ^ (j - 1)) fuel := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ h; omega
  | succ f ih =>
    intro j h1 h2 h3
    simp only [loopE]
    have hdj : (q - 1) * q ^ (j - 1) ∣ r :=
      dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q (by omega))) hd
    rw [if_pos (Nat.mod_eq_zero_of_dvd hdj)]
    rcases Nat.eq_or_lt_of_le h2 with h4 | h4
    · subst h4
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · apply List.mem_append_right
      have := ih (j + 1) (by omega) (by omega) (by omega)
      rwa [show q ^ (j + 1) = q ^ j * q by ring, show j + 1 - 1 = (j - 1) + 1 by omega,
        pow_succ, ← mul_assoc] at this

theorem totient_split {q e y : ℕ} (hq : q.Prime) (he : 1 ≤ e) (hy : ¬ q ∣ y) :
    Nat.totient (q ^ e * y) = (q - 1) * q ^ (e - 1) * Nat.totient y := by
  have hc : Nat.Coprime (q ^ e) y := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hy)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow hq (by omega)]
  ring

theorem srch_complete : ∀ (L : List ℕ) (x : ℕ), x ≠ 0 → (∀ q ∈ L, q.Prime) →
    (∀ p, p.Prime → p ∣ x → p ∈ L) → x ∈ srch L (Nat.totient x) := by
  intro L
  induction L with
  | nil =>
    intro x hx _ hp
    have : x = 1 := by
      by_contra h1
      exact absurd (hp _ (Nat.minFac_prime h1) (Nat.minFac_dvd x)) (by simp)
    subst this
    simp [srch]
  | cons q L ih =>
    intro x hx hL hp
    have hq : q.Prime := hL q (by simp)
    simp only [srch]
    by_cases hqx : q ∣ x
    · apply List.mem_append_right
      obtain ⟨e, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx q hq.one_lt.ne'
      have he : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · subst h; simp at hqx; exact absurd hqx hy
        · exact h
      have hy0 : y ≠ 0 := by rintro rfl; simp at hx
      have hyL : y ∈ srch L (Nat.totient y) := by
        apply ih y hy0 (fun q' hq' => hL q' (by simp [hq']))
        intro p hpp hpy
        have := hp p hpp (dvd_mul_of_dvd_right hpy _)
        rcases List.mem_cons.mp this with h | h
        · subst h; exact absurd hpy hy
        · exact h
      rw [totient_split hq he hy]
      have hpos : 0 < (q - 1) * q ^ (e - 1) := Nat.mul_pos (by have := hq.two_le; omega)
        (pow_pos hq.pos _)
      have hdiv : (q - 1) * q ^ (e - 1) * Nat.totient y / ((q - 1) * q ^ (e - 1)) = Nat.totient y :=
        Nat.mul_div_cancel_left _ hpos
      have hm := loopE_mem (srch L) q ((q - 1) * q ^ (e - 1) * Nat.totient y) e y (by rw [hdiv]; exact hyL)
        (Dvd.intro _ rfl) ((q - 1) * q ^ (e - 1) * Nat.totient y) 1 le_rfl he (by
          have h1 : q ^ (e - 1) ≤ (q - 1) * q ^ (e - 1) * Nat.totient y := by
            have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hy0)
            have h2 : 1 ≤ q - 1 := by have := hq.two_le; omega
            calc q ^ (e - 1) = 1 * q ^ (e - 1) * 1 := by ring
              _ ≤ (q - 1) * q ^ (e - 1) * Nat.totient y := Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) this
          have h3 : e - 1 < q ^ (e - 1) := Nat.lt_pow_self hq.one_lt
          omega)
      simpa using hm
    · apply List.mem_append_left
      apply ih x hx (fun q' hq' => hL q' (by simp [hq']))
      intro p hpp hpx
      rcases List.mem_cons.mp (hp p hpp hpx) with h | h
      · subst h; exact absurd hpx hqx
      · exact h

theorem f_pre {x y : ℕ} (hy : 2 ≤ y) (h : phiPlusOne x = y) : x ∈ srch (Q (y - 1)) (y - 1) := by
  unfold phiPlusOne at h
  have hx : x ≠ 0 := by rintro rfl; simp at h; omega
  have ht : Nat.totient x = y - 1 := by omega
  rw [← ht]
  apply srch_complete _ x hx (fun q hq => Q_prime hq)
  intro p hp hpx
  apply Q_mem (by omega) hp
  rw [← Nat.totient_prime hp]
  exact Nat.totient_dvd_of_dvd hpx

/-- The simultaneous odd inverse closure of all 29 qualifying primes,
including the three Fermat primes that the target permits us to omit. -/
private def S : List ℕ :=
  [
    5, 13, 17, 21, 25, 29, 33, 35, 37, 39, 41, 45, 51, 53, 55, 57,
    61, 63, 69, 73, 75, 77, 81, 87, 89, 91, 93, 95, 97, 99, 101, 109,
    111, 113, 115, 117, 119, 121, 123, 125, 133, 135, 137, 141, 143, 145, 149, 153,
    155, 157, 161, 165, 169, 171, 173, 175, 177, 181, 183, 185, 187, 189, 193, 195,
    197, 201, 203, 205, 207, 209, 213, 215, 217, 219, 221, 225, 229, 231, 233, 235,
    237, 241, 245, 247, 249, 253, 257, 259, 261, 265, 267, 269, 273, 275, 277, 279,
    281, 285, 287, 289, 291, 293, 295, 297, 299, 301, 303, 305, 309, 315, 319, 321,
    323, 325, 327, 329, 333, 335, 339, 341, 343, 345, 351, 355, 357, 361, 363, 365,
    369, 375, 381, 385, 387, 393, 399, 403, 405, 407, 411, 415, 417, 423, 425, 427,
    429, 435, 441, 447, 453, 455, 459, 465, 475, 483, 485, 489, 495, 501, 513, 519,
    525, 535, 537, 543, 549, 555, 561, 567, 573, 575, 579, 585, 591, 595, 605, 615,
    625, 627, 651, 663, 675, 681, 689, 693, 699, 705, 725, 753, 759, 765, 771, 785,
    789, 795, 807, 843, 845, 865, 879, 885, 939, 949, 957, 985, 1041, 1059, 1065, 1079,
    1113, 1149, 1173, 1185, 1235, 1295, 1299, 1325, 1329, 1335, 1377, 1437, 1443, 1533, 1563, 1635,
    1665, 1671, 1743, 1749, 1755, 1761, 1779, 1965, 1995, 2057, 2157, 2225, 2235, 2505, 2595, 2643,
    2703, 2785, 2829, 2937, 2949, 3029, 3795, 3835, 4893, 5235, 6195, 7341, 11013, 16521, 20675, 27291
  ]

private def checkNode (y : ℕ) : Bool :=
  decide (3 ≤ y ∧ y ≤ 27291) &&
    (srch (Q (y - 1)) (y - 1)).all (fun x => decide (x % 2 = 0) || S.contains x)

set_option maxRecDepth 10000 in
private theorem closed : S.all checkNode = true := by
  decide +kernel

private theorem node {y : ℕ} (hy : y ∈ S) :
    (3 ≤ y ∧ y ≤ 27291) ∧
      ∀ x ∈ srch (Q (y - 1)) (y - 1), x % 2 = 0 ∨ x ∈ S := by
  have h := List.all_eq_true.mp closed y hy
  simpa only [checkNode, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] using h

private theorem predecessor {x y : ℕ} (hx : Odd x) (hy : y ∈ S)
    (h : phiPlusOne x = y) : x ∈ S := by
  obtain ⟨⟨hlo, _⟩, hmem⟩ := node hy
  exact (hmem x (f_pre (by omega) h)).resolve_left (by have := Nat.odd_iff.mp hx; omega)

private theorem terminals :
    ∀ p < 301, isP p = true → p % 4 = 1 → S.contains p = true := by
  decide +kernel

private theorem firstArrival {p : ℕ} (hp : p ∈ S) (k n : ℕ) (hn : Odd n)
    (hit : phiPlusOne^[k] n = p) (first : ∀ j < k, phiPlusOne^[j] n ≠ p) :
    n ∈ S ∧ k ≤ n := by
  induction k generalizing n with
  | zero =>
    change n = p at hit
    exact ⟨hit.symm ▸ hp, Nat.zero_le _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hit
    have hn3 : 2 < n := by
      by_contra! h
      have h1 : n = 1 := by have := Nat.odd_iff.mp hn; omega
      have h12 : phiPlusOne 1 = 2 := by decide
      have h22 : phiPlusOne 2 = 2 := by decide
      rw [h1, h12, Function.iterate_fixed h22] at hit
      have := (node hp).1.1
      omega
    have hodd : Odd (phiPlusOne n) := (Nat.totient_even hn3).add_one
    obtain ⟨hmem, hk⟩ := ih _ hodd hit (fun j hj =>
      first (j + 1) (Nat.succ_lt_succ hj))
    have hne : phiPlusOne n ≠ n := by
      intro he
      rw [he] at hit
      exact first k (Nat.lt_succ_self k) hit
    have hle : phiPlusOne n ≤ n := Nat.totient_lt n (by omega)
    exact ⟨predecessor hn hmem rfl, by omega⟩

end OddTotientStarts

open OddTotientStarts

theorem OMA.solution : OMA.R_oeis_a039650_R1_H1_R1.H1 := by
  intro p hbound hp hmod _
  have hmem : p ∈ S := List.contains_iff_mem.mp
    (terminals p (by omega) ((isP_iff p).mpr hp) hmod)
  refine ⟨27291, ?_⟩
  intro n k hn hit first
  obtain ⟨h, hk⟩ := firstArrival hmem k n hn hit first
  exact hk.trans (node h).1.2
