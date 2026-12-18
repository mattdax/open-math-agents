import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1
import Mathlib

lemma sumD : ∀ (L : List ℕ) (r : ℕ), L.length ≤ r → ∑ i ∈ Finset.range r, L.getD i 0 = L.sum
  | [], r, _ => by simp
  | _ :: _, 0, hr => by simp at hr
  | a :: L, r + 1, hr => by
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [sumD L r (by simpa using hr), add_comm]

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1.H1 := by
  intro hA r hr hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn, hv⟩ := hA r hr N
  obtain ⟨S, hcard, hfull, hsum⟩ := hN n hn
  refine hv (fun i => S.toList.getD i 0) (fun i => ?_) ?_
  · by_cases h : (i : ℕ) < S.toList.length
    · rw [List.getD_eq_getElem _ _ h]
      exact hfull _ (Multiset.mem_toList.mp (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (not_lt.mp h)]
      intro p hp
      simp at hp
  · rw [Fin.sum_univ_eq_sum_range (fun i => S.toList.getD i 0) r,
      sumD _ _ (by rw [Multiset.length_toList]; exact hcard), Multiset.sum_toList]
    exact hsum.symm
