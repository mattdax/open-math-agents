import OMAReductions.R_Erdos572_erdos_572_R2_H2_R1
import Mathlib

open Polynomial Finset

-- Credit: @mattdax
-- Wenger graph W_4(q): point (a,b1,b2,b3,b4) is adjacent to line [x,y1,y2,y3,y4] iff
-- y_j = a*y_(j-1) - b_j (y_0 = x). A 10-cycle p0 l0 p1 l1 ... p4 l4 gives, for the line differences,
-- l_(i+1) - l_i = c_i * (1, a, a^2, a^3, a^4) with a = a_(i+1), c_i != 0; summing around the cycle gives
-- sum_i c_i a_i^k = 0 for k = 0..4. Consecutive a's differ, so on a 5-cycle some value occurs once,
-- and evaluating the polynomial prod_(i != s) (t - a_i) kills every other term: c_s = 0, contradiction.

namespace OMA.Erdos572R5


theorem single_exists {F : Type*} [DecidableEq F] (α : Fin 5 → F) (hα : ∀ i, α i ≠ α (i + 1)) :
    ∃ s, ∀ i, i ≠ s → α i ≠ α s := by
  by_contra h
  push Not at h
  have h0 : α 0 ≠ α 1 := hα 0
  have h1 : α 1 ≠ α 2 := hα 1
  have h2 : α 2 ≠ α 3 := hα 2
  have h3 : α 3 ≠ α 4 := hα 3
  have h4 : α 4 ≠ α 0 := hα 4
  have P0 : α 2 = α 0 ∨ α 3 = α 0 := by
    obtain ⟨j, hj, e⟩ := h 0
    fin_cases j
    · exact absurd rfl hj
    · exact absurd e.symm h0
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e h4
  have P1 : α 3 = α 1 ∨ α 4 = α 1 := by
    obtain ⟨j, hj, e⟩ := h 1
    fin_cases j
    · exact absurd e h0
    · exact absurd rfl hj
    · exact absurd e.symm h1
    · exact Or.inl e
    · exact Or.inr e
  have P2 : α 4 = α 2 ∨ α 0 = α 2 := by
    obtain ⟨j, hj, e⟩ := h 2
    fin_cases j
    · exact Or.inr e
    · exact absurd e h1
    · exact absurd rfl hj
    · exact absurd e.symm h2
    · exact Or.inl e
  have P3 : α 0 = α 3 ∨ α 1 = α 3 := by
    obtain ⟨j, hj, e⟩ := h 3
    fin_cases j
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e h2
    · exact absurd rfl hj
    · exact absurd e.symm h3
  have P4 : α 1 = α 4 ∨ α 2 = α 4 := by
    obtain ⟨j, hj, e⟩ := h 4
    fin_cases j
    · exact absurd e.symm h4
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e h3
    · exact absurd rfl hj
  clear h hα
  rcases P0 with e0 | e0 <;> rcases P1 with e1 | e1 <;> rcases P2 with e2 | e2 <;>
    rcases P3 with e3 | e3 <;> rcases P4 with e4 | e4 <;> grind

theorem core {F : Type*} [Field F] [DecidableEq F] (α c : Fin 5 → F)
    (hα : ∀ i, α i ≠ α (i + 1)) (hc : ∀ i, c i ≠ 0)
    (hsum : ∀ k : ℕ, k ≤ 4 → ∑ i, c i * α i ^ k = 0) : False := by
  obtain ⟨s, hs⟩ := single_exists α hα
  set g : F[X] := ∏ i ∈ univ.erase s, (X - C (α i)) with hg
  have hdeg : g.natDegree < 5 := by
    rw [hg, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have h1 : ∑ i, c i * g.eval (α i) = 0 := by
    simp_rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hsum k (by simpa [Nat.lt_succ_iff] using hk)
    calc ∑ i, c i * (g.coeff k * α i ^ k) = g.coeff k * ∑ i, c i * α i ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single s] at h1
  · have hne : g.eval (α s) ≠ 0 := by
      rw [hg, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.2 (hs i (Finset.ne_of_mem_erase hi)).symm
    exact (mul_ne_zero (hc s) hne) h1
  · intro i _ his
    have : g.eval (α i) = 0 := by
      rw [hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨his, Finset.mem_univ i⟩) (by simp)
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

theorem decagon {F : Type*} [Field F] [DecidableEq F] (p l : Fin 5 → Fin 5 → F)
    (inc1 : ∀ i : Fin 5, ∀ j : Fin 4, l i j.succ = p i 0 * l i j.castSucc - p i j.succ)
    (inc2 : ∀ i : Fin 5, ∀ j : Fin 4, l i j.succ = p (i + 1) 0 * l i j.castSucc - p (i + 1) j.succ)
    (hp : ∀ i, p i ≠ p (i + 1)) (hl : ∀ i, l i ≠ l (i + 1)) : False := by
  have ha : ∀ i, p i 0 ≠ p (i + 1) 0 := by
    intro i h
    apply hp i
    funext j
    refine Fin.cases h (fun k => ?_) j
    have e1 := inc1 i k
    have e2 := inc2 i k
    rw [← h] at e2
    linear_combination e1 - e2
  have step : ∀ i : Fin 5, ∀ j : Fin 4,
      l (i + 1) j.succ - l i j.succ = p (i + 1) 0 * (l (i + 1) j.castSucc - l i j.castSucc) := by
    intro i j
    have e1 := inc1 (i + 1) j
    have e2 := inc2 i j
    linear_combination e1 - e2
  have clo : ∀ i j : Fin 5,
      l (i + 1) j - l i j = p (i + 1) 0 ^ (j : ℕ) * (l (i + 1) 0 - l i 0) := by
    intro i j
    have h1 := step i 0
    have h2 := step i 1
    have h3 := step i 2
    have h4 := step i 3
    simp at h1 h2 h3 h4
    fin_cases j
    · simp
    · simpa using h1
    · simp
      rw [h2, h1]; ring
    · simp
      rw [h3, h2, h1]; ring
    · simp
      rw [h4, h3, h2, h1]; ring
  have hc : ∀ i, l (i + 1) 0 - l i 0 ≠ 0 := by
    intro i h
    apply hl i
    funext j
    have := clo i j
    rw [h, mul_zero] at this
    exact (sub_eq_zero.1 this).symm
  have hsum : ∀ k : ℕ, k ≤ 4 → ∑ i, (l (i + 1) 0 - l i 0) * p (i + 1) 0 ^ k = 0 := by
    intro k hk
    have hk' : (⟨k, by omega⟩ : Fin 5) = ⟨k, by omega⟩ := rfl
    have e : ∀ i, (l (i + 1) 0 - l i 0) * p (i + 1) 0 ^ k = l (i + 1) ⟨k, by omega⟩ - l i ⟨k, by omega⟩ := by
      intro i
      rw [clo i ⟨k, by omega⟩]
      simp
      ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib]
    have := Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) (fun i => l (i + 1) ⟨k, by omega⟩)
      (fun i => l i ⟨k, by omega⟩) (fun i => rfl)
    rw [this, sub_self]
  exact core (fun i => p (i + 1) 0) (fun i => l (i + 1) 0 - l i 0) (fun i => ha (i + 1)) hc hsum


theorem fin5_forall {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem ten_false {q : ℕ} [Fact q.Prime]
    (G : SimpleGraph ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ p p', ¬ G.Adj (Sum.inr p) (Sum.inr p'))
    (hlr : ∀ (p l : Fin 5 → ZMod q), G.Adj (Sum.inl p) (Sum.inr l) ↔
      (∀ j : Fin 4, l j.succ = p 0 * l j.castSucc - p j.succ))
    (w : Fin 10 → (Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q))
    (hinj : Function.Injective w)
    (hadj : ∀ i : Fin 10, G.Adj (w i) (w (i + 1))) : False := by
  have hrl : ∀ (p l : Fin 5 → ZMod q), G.Adj (Sum.inr l) (Sum.inl p) ↔
      (∀ j : Fin 4, l j.succ = p 0 * l j.castSucc - p j.succ) := fun p l => by
    rw [G.adj_comm]; exact hlr p l
  have a0 := hadj 0
  have a1 := hadj 1
  have a2 := hadj 2
  have a3 := hadj 3
  have a4 := hadj 4
  have a5 := hadj 5
  have a6 := hadj 6
  have a7 := hadj 7
  have a8 := hadj 8
  have a9 : G.Adj (w 9) (w 0) := by simpa using hadj 9
  have n02 : w 0 ≠ w 2 := fun h => by simpa using hinj h
  have n24 : w 2 ≠ w 4 := fun h => by simpa using hinj h
  have n46 : w 4 ≠ w 6 := fun h => by simpa using hinj h
  have n68 : w 6 ≠ w 8 := fun h => by simpa using hinj h
  have n80 : w 8 ≠ w 0 := fun h => by simpa using hinj h
  have n13 : w 1 ≠ w 3 := fun h => by simpa using hinj h
  have n35 : w 3 ≠ w 5 := fun h => by simpa using hinj h
  have n57 : w 5 ≠ w 7 := fun h => by simpa using hinj h
  have n79 : w 7 ≠ w 9 := fun h => by simpa using hinj h
  have n91 : w 9 ≠ w 1 := fun h => by simpa using hinj h
  simp only [show (0 : Fin 10) + 1 = 1 from rfl, show (1 : Fin 10) + 1 = 2 from rfl,
    show (2 : Fin 10) + 1 = 3 from rfl, show (3 : Fin 10) + 1 = 4 from rfl,
    show (4 : Fin 10) + 1 = 5 from rfl, show (5 : Fin 10) + 1 = 6 from rfl,
    show (6 : Fin 10) + 1 = 7 from rfl, show (7 : Fin 10) + 1 = 8 from rfl,
    show (8 : Fin 10) + 1 = 9 from rfl] at a0 a1 a2 a3 a4 a5 a6 a7 a8
  clear hadj hinj
  generalize w 0 = v0 at *
  generalize w 1 = v1 at *
  generalize w 2 = v2 at *
  generalize w 3 = v3 at *
  generalize w 4 = v4 at *
  generalize w 5 = v5 at *
  generalize w 6 = v6 at *
  generalize w 7 = v7 at *
  generalize w 8 = v8 at *
  generalize w 9 = v9 at *
  rcases v0 with p0 | l0
  · -- left start
      rcases v1 with _bad1 | l1
      · exact hll _ _ a0
      rcases v2 with p2 | _bad2
      swap
      · exact hrr _ _ a1
      rcases v3 with _bad3 | l3
      · exact hll _ _ a2
      rcases v4 with p4 | _bad4
      swap
      · exact hrr _ _ a3
      rcases v5 with _bad5 | l5
      · exact hll _ _ a4
      rcases v6 with p6 | _bad6
      swap
      · exact hrr _ _ a5
      rcases v7 with _bad7 | l7
      · exact hll _ _ a6
      rcases v8 with p8 | _bad8
      swap
      · exact hrr _ _ a7
      rcases v9 with _bad9 | l9
      · exact hll _ _ a8
      exact decagon ![p0, p2, p4, p6, p8] ![l1, l3, l5, l7, l9]
        (fin5_forall ((hlr _ _).1 a0) ((hlr _ _).1 a2) ((hlr _ _).1 a4) ((hlr _ _).1 a6) ((hlr _ _).1 a8))
        (fin5_forall ((hrl _ _).1 a1) ((hrl _ _).1 a3) ((hrl _ _).1 a5) ((hrl _ _).1 a7) ((hrl _ _).1 a9))
        (fin5_forall (fun h => n02 (congrArg Sum.inl h)) (fun h => n24 (congrArg Sum.inl h)) (fun h => n46 (congrArg Sum.inl h)) (fun h => n68 (congrArg Sum.inl h)) (fun h => n80 (congrArg Sum.inl h)))
        (fin5_forall (fun h => n13 (congrArg Sum.inr h)) (fun h => n35 (congrArg Sum.inr h)) (fun h => n57 (congrArg Sum.inr h)) (fun h => n79 (congrArg Sum.inr h)) (fun h => n91 (congrArg Sum.inr h)))
  · -- right start
      rcases v1 with p1 | _bad1
      swap
      · exact hrr _ _ a0
      rcases v2 with _bad2 | l2
      · exact hll _ _ a1
      rcases v3 with p3 | _bad3
      swap
      · exact hrr _ _ a2
      rcases v4 with _bad4 | l4
      · exact hll _ _ a3
      rcases v5 with p5 | _bad5
      swap
      · exact hrr _ _ a4
      rcases v6 with _bad6 | l6
      · exact hll _ _ a5
      rcases v7 with p7 | _bad7
      swap
      · exact hrr _ _ a6
      rcases v8 with _bad8 | l8
      · exact hll _ _ a7
      rcases v9 with p9 | _bad9
      swap
      · exact hrr _ _ a8
      exact decagon ![p9, p1, p3, p5, p7] ![l0, l2, l4, l6, l8]
        (fin5_forall ((hlr _ _).1 a9) ((hlr _ _).1 a1) ((hlr _ _).1 a3) ((hlr _ _).1 a5) ((hlr _ _).1 a7))
        (fin5_forall ((hrl _ _).1 a0) ((hrl _ _).1 a2) ((hrl _ _).1 a4) ((hrl _ _).1 a6) ((hrl _ _).1 a8))
        (fin5_forall (fun h => n91 (congrArg Sum.inl h)) (fun h => n13 (congrArg Sum.inl h)) (fun h => n35 (congrArg Sum.inl h)) (fun h => n57 (congrArg Sum.inl h)) (fun h => n79 (congrArg Sum.inl h)))
        (fin5_forall (fun h => n02 (congrArg Sum.inr h)) (fun h => n24 (congrArg Sum.inr h)) (fun h => n46 (congrArg Sum.inr h)) (fun h => n68 (congrArg Sum.inr h)) (fun h => n80 (congrArg Sum.inr h)))

theorem exists_graph (q : ℕ) [Fact q.Prime] :
    ∃ G : SimpleGraph ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)),
      (∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p')) ∧ (∀ p p', ¬ G.Adj (Sum.inr p) (Sum.inr p')) ∧
      (∀ (p l : Fin 5 → ZMod q), G.Adj (Sum.inl p) (Sum.inr l) ↔
        (∀ j : Fin 4, l j.succ = p 0 * l j.castSucc - p j.succ)) := by
  refine ⟨SimpleGraph.fromRel (fun u v => Sum.elim (fun p => Sum.elim (fun _ => False)
    (fun l => ∀ j : Fin 4, l j.succ = p 0 * l j.castSucc - p j.succ) v) (fun _ => False) u),
    ?_, ?_, ?_⟩
  · intro p p'; simp [SimpleGraph.fromRel_adj]
  · intro p p'; simp [SimpleGraph.fromRel_adj]
  · intro p l; simp [SimpleGraph.fromRel_adj]

open Classical in
theorem edges_ge_map {q : ℕ} [Fact q.Prime] {n : ℕ}
    (G : SimpleGraph ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)))
    (hlr : ∀ (p l : Fin 5 → ZMod q), G.Adj (Sum.inl p) (Sum.inr l) ↔
      (∀ j : Fin 4, l j.succ = p 0 * l j.castSucc - p j.succ))
    (e : ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)) ↪ Fin n) :
    q ^ 6 ≤ (G.map e).edgeFinset.card := by
  have h : (Finset.univ : Finset ((Fin 5 → ZMod q) × ZMod q)).card ≤
      (G.map e).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => s(e (Sum.inl t.1), e (Sum.inr ![t.2, t.1 0 * t.2 - t.1 1,
        t.1 0 * (t.1 0 * t.2 - t.1 1) - t.1 2,
        t.1 0 * (t.1 0 * (t.1 0 * t.2 - t.1 1) - t.1 2) - t.1 3,
        t.1 0 * (t.1 0 * (t.1 0 * (t.1 0 * t.2 - t.1 1) - t.1 2) - t.1 3) - t.1 4]))) ?_ ?_
    · intro t _
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, (hlr _ _).2 ?_, rfl, rfl⟩
      intro j
      fin_cases j <;> simp
    · rintro ⟨p, x⟩ _ ⟨p', x'⟩ _ h
      simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Sum.inl.injEq, Sum.inr.injEq] at h1 h2
        subst h1
        have := congrFun h2 0
        simp at this
        subst this
        rfl
      · simp at h1
  simpa [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc] using h

theorem free_map {q : ℕ} [Fact q.Prime] {n : ℕ}
    (G : SimpleGraph ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ p p', ¬ G.Adj (Sum.inr p) (Sum.inr p'))
    (hlr : ∀ (p l : Fin 5 → ZMod q), G.Adj (Sum.inl p) (Sum.inr l) ↔
      (∀ j : Fin 4, l j.succ = p 0 * l j.castSucc - p j.succ))
    (e : ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)) ↪ Fin n) :
    (SimpleGraph.cycleGraph 10).Free (G.map e) := by
  have cyc : ∀ i : Fin 10, (SimpleGraph.cycleGraph 10).Adj i (i + 1) := fun i => by
    rw [SimpleGraph.cycleGraph_adj]; right; exact add_sub_cancel_left _ _
  rintro ⟨c⟩
  have hmem : ∀ i, ∃ u, e u = c.toHom i := by
    intro i
    obtain ⟨u, v, -, hu, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 (c.toHom.map_adj (cyc i))
    exact ⟨u, hu⟩
  choose w hw using hmem
  refine ten_false G hll hrr hlr w ?_ fun i => ?_
  · intro i j hij
    apply c.injective'
    rw [← hw i, ← hw j, hij]
  · obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).1 (c.toHom.map_adj (cyc i))
    have h1 : u = w i := e.injective (by rw [hu, hw])
    have h2 : v = w (i + 1) := e.injective (by rw [hv, hw])
    rwa [h1, h2] at huv

theorem ext_ge {q : ℕ} [Fact q.Prime] (n : ℕ) (hn : 2 * q ^ 5 ≤ n) :
    q ^ 6 ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10) := by
  classical
  obtain ⟨G, hll, hrr, hlr⟩ := exists_graph q
  have hle : Fintype.card ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)) ≤ n := by
    simp only [Fintype.card_sum, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega
  let e : ((Fin 5 → ZMod q) ⊕ (Fin 5 → ZMod q)) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hle)
  have h1 := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map G hll hrr hlr e)
  rw [Fintype.card_fin] at h1
  exact (edges_ge_map G hlr e).trans h1

theorem k5 : ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (5 + 1) ≤ C ^ 5 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * 5)) ^ 5 := by
  refine ⟨148, 64, by norm_num, fun n hn => ?_⟩
  show n ^ 6 ≤ 148 ^ 5 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10) ^ 5
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.findGreatest (fun m => 2 * m ^ 5 ≤ n) n := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := hm ▸ Nat.le_findGreatest (P := fun m => 2 * m ^ 5 ≤ n) (by omega)
    (by norm_num; omega)
  have hmle : 2 * m ^ 5 ≤ n := hm ▸ Nat.findGreatest_spec (P := fun m => 2 * m ^ 5 ≤ n) (m := 2)
    (by omega) (by norm_num; omega)
  have hm1 : m + 1 ≤ n := by
    have := Nat.le_self_pow (by norm_num : 5 ≠ 0) m
    omega
  have hmax : ¬ 2 * (m + 1) ^ 5 ≤ n :=
    Nat.findGreatest_is_greatest (P := fun m => 2 * m ^ 5 ≤ n) (by omega) hm1
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpm : p ≤ m := by omega
  have hmp : m + 1 ≤ 2 * p := by omega
  have h1 : 2 * p ^ 5 ≤ n := by
    have := Nat.pow_le_pow_left hpm 5
    omega
  have h2 : n < 64 * p ^ 5 := by
    have h3 := Nat.pow_le_pow_left hmp 5
    have : n < 2 * (m + 1) ^ 5 := by omega
    calc n < 2 * (m + 1) ^ 5 := this
      _ ≤ 2 * (2 * p) ^ 5 := by omega
      _ = 64 * p ^ 5 := by ring
  have hE := ext_ge (q := p) n h1
  calc n ^ 6 ≤ (64 * p ^ 5) ^ 6 := Nat.pow_le_pow_left h2.le 6
    _ = 68719476736 * (p ^ 6) ^ 5 := by ring
    _ ≤ 68719476736 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10)) ^ 5 := by
      gcongr
    _ ≤ 148 ^ 5 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10)) ^ 5 := by
      gcongr; norm_num

end OMA.Erdos572R5

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2_H2_R1.H1 := OMA.Erdos572R5.k5
