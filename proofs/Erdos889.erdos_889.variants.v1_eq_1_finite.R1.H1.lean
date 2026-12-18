import OMAReductions.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1
import Mathlib

open Finset Nat

lemma v_eq (n k : ℕ) :
    Erdos889.v n k = ((n + k).primeFactors.filter (fun p ↦ k < p)).card := by
  unfold Erdos889.v
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have := hpp.two_le
  constructor
  · intro h
    by_contra hle
    refine h (k - p) (Finset.mem_range.mpr (by omega)) ?_
    rw [show n + k = n + (k - p) + p by omega] at hpd
    exact (Nat.dvd_add_left (dvd_refl p)).mp hpd
  · intro hkp i hi hdvd
    have hik := Finset.mem_range.mp hi
    have h1 := Nat.dvd_sub hpd hdvd
    rw [show n + k - (n + i) = k - i by omega] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega

lemma card_le_one_of_large (n k : ℕ) (hk : n ≤ k ^ 2) :
    ((n + k).primeFactors.filter (fun p ↦ k < p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  obtain ⟨hp1, hpk⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq1, hqk⟩ := Finset.mem_filter.mp hq
  have hn0 := (Nat.mem_primeFactors.mp hp1).2.2
  have := Nat.le_of_dvd (by omega)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp1)
        (Nat.prime_of_mem_primeFactors hq1)).mpr hpq)
      (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hq1))
  nlinarith [Nat.mul_le_mul hpk hqk]

lemma exists_one (n : ℕ) (hn : 0 < n) : ∃ k, 1 ≤ k ∧ 1 ≤ Erdos889.v n k := by
  obtain ⟨P, hP, hPp⟩ := Nat.exists_infinite_primes (n + 1)
  refine ⟨P - n, by omega, ?_⟩
  rw [v_eq, show n + (P - n) = P by omega]
  exact Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hPp, dvd_refl P, hPp.ne_zero⟩, by omega⟩⟩

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H1 := by
  unfold OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R1.H1
  intro n hn
  have key : Erdos889.v_l 1 n = 1 ↔ ∀ k, 1 ≤ k → Erdos889.v n k ≤ 1 := by
    unfold Erdos889.v_l
    constructor
    · intro h k hk
      have : (Erdos889.v n k : ℕ∞) ≤ 1 := by
        rw [← h]
        exact le_iSup₂ (f := fun k (_ : k ≥ 1) => (Erdos889.v n k : ℕ∞)) k hk
      exact_mod_cast this
    · intro h
      refine le_antisymm (iSup₂_le fun k hk => by exact_mod_cast h k hk) ?_
      obtain ⟨k, hk, hv⟩ := exists_one n hn
      calc (1 : ℕ∞) ≤ (Erdos889.v n k : ℕ∞) := by exact_mod_cast hv
        _ ≤ _ := le_iSup₂ (f := fun k (_ : k ≥ 1) => (Erdos889.v n k : ℕ∞)) k hk
  rw [key]
  refine ⟨fun h k hk _ => ?_, fun h k hk => ?_⟩
  · rw [← v_eq]
    exact h k hk
  · rw [v_eq]
    by_cases hkn : k ^ 2 < n
    · exact h k hk hkn
    · exact card_le_one_of_large n k (by omega)
