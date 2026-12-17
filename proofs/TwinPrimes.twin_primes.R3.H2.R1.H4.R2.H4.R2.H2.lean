import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2
import Mathlib

-- Credit: @mattdax

/-
# Clipped generalized weights in both coordinates

For linear logarithmic cutoffs, remove the contribution of the
moving twin count. Bound the difference uniformly down to zero
and compute its pointwise limits at fixed positive cutoffs.
Integrating twice generates a cubic cutoff. Hold this constant
after 1/3 and integrate k more times. The two calibration coefficients
are exponentially close to k+3 and 1 up to polynomial factors.
The coefficient on the twin count lies in [0,1].
Prime distribution and elementary estimates adapted from mse-511808
assembled by @deetilya, including @wispiANt, @LordMike, @Oceanswave
and large-sieve inputs from @Kay0k1 in Erdos968 and OpenAI's
OAI.NumberTheory.PrimeGaps (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.lean
The arithmetic estimates use parts of the Hardy–Littlewood Type Ib
tail proof of @Oceanswave. Here the needed PNT bound follows at the trivial
character directly from the Siegel–Walfisz estimate in the distribution proof.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
-/

section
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

abbrev Ja (q:ℕ):=DirichletCharacter ℂ q

namespace OAI

namespace LargePrimeGaps
open Filter
open Set MeasureTheory
open scoped Topology ContDiff

def Ww (k n:ℕ):ℕ:= (arithZeta^k) n

lemma Ja7 (k n:ℕ) :
   Ww (k+1) n=∑ d∈n.divisors,Ww k d:= by
 simp only [Ww,pow_succ,ArithmeticFunction.mul_zeta_apply]

lemma Jbu (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) =
     ∑ x∈s,f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div,← cast_mul,Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _=∑ x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=_:= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [sum_comm]

lemma XZ (k Q:ℕ) :
   (∑ q∈IccF 1 Q,(Ww k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q=0
   · subst Q; simp
   · have hQ1:1≤Q:= one_le_iff_ne_zeroN.mpr hQ
     simp only [Ww,pow_zero,ArithmeticFunction.one_apply,Nat.cast_ite,cast_one,CharP.cast_eq_zero,ite_div,one_div,zero_div,Finset.sum_ite_eq',Finset.mem_Icc,Std.le_refl,hQ1,and_self,↓reduceIte,inv_one]
 | succ k ih =>
   have h:= Jbu (fun n=>(Ww k n:ℝ))
     (fun n=>cast_nonneg _) Q
   simp only [Ja7,Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg fun _ _=>inv_nonneg.mpr (cast_nonneg _))

def JaX (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n∈(IocF L U).filter (fun n=>n%q=c),f n

def Zd (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 JaX f 0 Y q c

def Jr (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0

lemma Ja6 (X:ℕ) {q c:ℕ} (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt X q c-(X:ℝ)/q.totient| ≤
     (Jr X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop,NNReal.coe_mk,floor_natCast,Jr] using hr

def Wr:Prop :=
 ∀ A:ℝ,0<A → ∃ b:ℝ,0<b∧∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x →
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (Jr x q:ℝ))≤M*x*(realLog x)^(-A)

lemma U1 {Q X:ℕ} (hQX:Q≤X) (hL:1≤realLog (X:ℝ)) :
   (harmonic Q:ℝ)≤2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ)≤(harmonic X:ℝ):= by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith only [hh,hmono,hL]
open Asymptotics
open Topology
open scoped Convolution Pointwise

def Zf (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
open scoped Classical in

def Jh (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 Zf x χ-if χ=1 then (x:ℂ) else 0

lemma Qj (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Zf x χ=
     (q.totient:ℂ)*(Zd mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold Zf
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [Zd,JaX,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp

lemma QN (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ=
     (q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [Jh,mul_sub,sum_sub_distrib]
 rw [Qj x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp

lemma Ux (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= QN x hq hc hcop
 calc
   _=‖(q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _=‖∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ‖:= congrArg norm hh.symm
   _≤∑ χ:Ja q,‖χ (c:ZMod q)⁻¹*Jh x χ‖:= norm_sum_le _ _
   _≤_:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

def Yl (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ)

lemma Jai (x:ℝ) (q:ℕ):0≤Yl x q:= by
 unfold Yl
 positivity

lemma Uw (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤Yl x q:= by
 change (Jr x q:ℝ)≤(⟨Yl x q,Jai x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (Ux x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le

lemma UN (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n=>¬Nat.Coprime n q∧mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:= by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:= mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':p.Prime:= Nat.prime_iff.mpr hp
   have hdp:p∣q:= by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= Nat.pow_le_pow_left hp'.two_le k
       _=n:= hpkn
       _≤X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>vonMangoldt_nonneg)
   _=realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _=_:= by rw [cast_pow,log_powR]

lemma JaA {q:ℕ} (hq:0<q) (χ:Ja q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one

lemma Ve (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Zf x χ-Zf x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h=>hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _=‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [Zf,sub_mul,sum_sub_distrib]
   _≤∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n=>¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:= UN _ hq
open scoped Classical in

lemma Vo (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ-Jh x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:Jh x χ-Jh x χ.primitiveCharacter=
     Zf x χ-Zf x χ.primitiveCharacter:= by
   simp only [Jh,JaA hq χ]
   ring
 rw [he]
 exact Ve x hq χ

lemma Xj (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ‖≤‖Jh x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (Jh x χ.primitiveCharacter)
   (Jh x χ-Jh x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (Vo x hq χ) _)

lemma VM (x:ℝ) {q:ℕ} (hq:0<q) :
   Yl x q≤
     (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (Ja q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold Yl
 calc
   _≤(∑ χ:Ja q,(‖Jh x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _=>Xj x hq χ)) hphi.le
   _=_:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
open scoped Classical in

def Jx (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive,
   ‖Jh x χ‖

lemma Vp (x:ℝ) (d:ℕ):0≤Jx x d:= by
 unfold Jx
 positivity
open scoped Classical in

lemma JaG (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,Jx x d:= by
 classical
 let i:Ja q → Sigma (Ja) :=
   fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (Ja) → Ja q :=
   fun p=>if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:Ja q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈univF.image i,‖Jh x p.2‖:= by rw [sum_image (fun _ _ _ _ h=>hi h)]
   _≤∑ p∈S,‖Jh x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>norm_nonneg _)
   _=_:= by rw [Finset.sum_sigma]; rfl

lemma QL (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (Uw x hq).trans
 apply (VM x hq).trans
 exact add_le_add_left (divRight_le (JaG x hq) (cast_nonneg _)) _

lemma QF (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q=∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:= by simp

lemma Jci (q:ℕ):Ww 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,Ja7]
 calc
   _=∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [Ww,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _=_:= by simp

lemma Qr (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q=>(Ww 2 q:ℝ)/(q:ℝ)) ?_)
   (XZ 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [Jci,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast QF q

lemma X5 (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq0
   have hk0:0<q/d:= Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _=∑ x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=(∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [sum_comm]
   _≤_:= mulLeft_le (Qr Q)
     (sum_nonneg (fun _ _=>div_nonneg (hf _) (cast_nonneg _)))

lemma V9 (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ))≤
     (∑ d∈IccF 1 Q,Jx x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _≤∑ q∈IccF 1 Q,((∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq=>QL x (memIccF.mp hq).1)
   _=(∑ q∈IccF 1 Q,(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _≤_:= by
     apply add_le_add (X5 _ (Vp x) Q)
     calc
       _≤∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _=_:= by simp [mul_assoc]

def Jc (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n=>if n≤T then f n else 0,by simp⟩

@[simp] lemma ZI (T n:ℕ) (f:ArithmeticFunction ℝ) :
   Jc T f n=if n≤T then f n else 0:= rfl

lemma Jbo (U V:ℕ) :
   mangoldt =
     Jc U mangoldt+
     Jc V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     Jc V (moebius:ArithmeticFunction ℝ)*
       Jc U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-Jc V moebius)*
       (mangoldt-Jc U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (Jc U mangoldt-mangoldt)*hmu

def Jg (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-Jc U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)

lemma Yz (U n:ℕ) :
   Jg U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [Jg,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]

lemma Qa (U n:ℕ) :
   0≤Jg U n:= by
 rw [Yz]
 exact sum_nonneg (fun _ _=>by split_ifs <;> positivity)

lemma Qb (U n:ℕ) :
   Jg U n≤realLog n:= by
 rw [Yz,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg

lemma VC {U n:ℕ} (hn:n≤U) :
   Jg U n=0:= by
 rw [Yz]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
open scoped ComplexConjugate

lemma Qp {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:= mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   linarith only [h]
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:= hh
   _=_:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring

lemma Wl {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i•v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:= Qp s (fun i=>‖c i‖)
     (fun i j=>‖inner ℂ (v i) (v j)‖) (fun _ _ _ _=>norm_nonneg _)
     (fun i _ j _=>by rw [←inner_conj_symm,Complex.norm_conj])

lemma Jbz {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i=>inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i•v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _=>sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (Wl s v c).trans
   calc
     _≤∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi=>mulLeft_le (hrows i hi) (sq_nonneg _))
     _=B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith only [hA,hn,norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A=A^2:= by ring
     _≤_:= hn2.trans hprod
     _=(B*‖x‖^2)*A:= by ring

def JI (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))

@[simp] lemma Jcr:JI 0=1:= by simp [JI]

@[simp] lemma Jcq (x:ℝ):‖JI x‖=1:= by simp [JI,Complex.norm_exp]

lemma JbY (x y:ℝ):JI (x+y)=JI x*JI y:= by
 unfold JI
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring

lemma JbO (x:ℝ):conj (JI x)=JI (-x):= by
 unfold JI
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring

lemma Jap (n:ℕ) (x:ℝ):JI ((n:ℝ)*x)=JI x^n:= by
 unfold JI
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring

lemma JaK {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖JI x-1‖:= by
 rw [JI,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith only [hx,pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have hpi:Real.pi≠0:= ne_of_gt pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith only [h]

lemma XS (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,JI ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= JaK hx
 have hn:0<‖JI x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (JI x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖JI x^N-1‖≤2:= by
   calc
     _≤‖JI x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _=2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,JI x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [Jap]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 linarith only [htimes]

lemma Jbc {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i∧t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i=>⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra hij
   have h:= hsep i hi j hj hij
   have hil:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:= lt_floor_add_one (t i)
   have hju:= lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith only [hjl,hiu,h,hil,hju]
 calc
   _≤∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ=>(1:ℝ)/k) hinj).symm
   _≤∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _=>by positivity)
   _=_:= by simp [harmonic_eq_sum_Icc]

lemma Qw {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= Jbc s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    linarith only [h],
     by nlinarith only [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     linarith only [h])
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm

@[simp] lemma Jcp (m:ℤ):JI m=1:= by
 unfold JI
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

lemma Jb7 (x:ℝ) (m:ℤ):JI (x-m)=JI x:= by
 rw [sub_eq_add_neg,JbY]
 have h:JI (-(m:ℝ))=1:= by simpa using Jcp (-m)
 rw [h,mul_one]

def Yr (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)

lemma U6 (x:ℝ):|Yr x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [Yr]
 exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

lemma JbV (x:ℝ):JI (Yr x)=JI x:= Jb7 _ _

lemma QJ (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,JI ((n:ℝ)*Yr x))=
     ∑ n∈rangeF N,JI ((n:ℝ)*x):= by
 simp_rw [Jap,JbV]

lemma VN {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|Yr (θ i-a)-Yr (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [Yr]
 convert h using 2
 push_cast
 ring

lemma YI {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j=>Yr (θ j-θ i)
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj hj0
   have h:= hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk hjk
   exact VN s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j=>decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply Qw _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(U6 _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:= hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= hhalf true
   have hm:= hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j=>0≤r j) (fun j=>1/|r j|)
   linarith only [hp,hm,he]
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _≤∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←QJ]
       exact XS N (U6 _) (hn j hj)
     _=(∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:= by linarith only [hrec]
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith only [hoff]

def Zo (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n=>JI (-((n:ℕ):ℝ)*θ))

lemma Qf (N:ℕ) (θ η:ℝ) :
   inner ℂ (Zo N θ) (Zo N η)=
     ∑ n∈rangeF N,JI ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 simp_rw [mul_comm (JI _)]
 simp_rw [JbO,←JbY]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>JI ((n:ℝ)*(θ-η))) N

lemma WZ (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (Zo N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 apply sum_congr rfl
 intro n _
 rw [JbO]
 congr 2
 ring

lemma Jal {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _=>by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (Zo N (θ i))
     (Zo N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [Qf]
   have hh:= YI s (fun i=>-θ i) hD
     (fun j hj k hk hjk m=>by
       have h:= hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):= by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:= Jbz s (fun i=>Zo N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [WZ,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h

lemma Jb4 (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)

lemma VG {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith only [he,hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith only [he,ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast hlo
     have h2:m<1:= by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul hrQ htQ
     _ = _:= by ring
 have hl:= Jb4 (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl

lemma VH (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r∧r<1∧r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= Jal s (fun r=>(r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m=>VG
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h

lemma JbN {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm

lemma Ua {q:ℕ} [NeZero q] (χ:Ja q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:Ja q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [JbN]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]

lemma QA {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:Ja q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [Ua,mul_comm]
 exact hh

lemma Up {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= QA hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h

def Z0 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (Ja q):= WithLp.toLp 2 (fun χ=>χ u)

lemma JbU {q:ℕ} [NeZero q] (χ:Ja q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]

lemma Jae {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (Z0 u) (Z0 v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,Z0]
 simp_rw [JbU]
 have he:(∑ χ:Ja q,χ v*χ (u.val⁻¹))=
     ∑ χ:Ja q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]

lemma Jbj {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (Z0 u) (Z0 v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [Jae]
   simp_rw [apply_ite norm]
   simp
 have h:= Wl univF (fun u:(ZMod q)ˣ=>Z0 u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,Z0,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h

def JY {q N:ℕ} (a:Fin N→ℂ) (χ:Ja q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)

def Jt {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)

lemma Qz {q:ℕ} {χ:Ja q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ

lemma Ja1 {q:ℕ} [NeZero q] (χ:Ja q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl

lemma Y8 {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:Ja q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*JY a χ=
     ∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (Qz hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold JY
 rw [mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*Jt a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,Jt]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*Jt (q:=q) a (u:ZMod q):= Ja1 _ _
   _=_:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
open scoped Classical in

lemma Jaz {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _=∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ=>‖z‖^2) (Y8 a hp)
       rwa [norm_mul,mul_pow,Up (Qz hp)] at h
     _≤∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
     _=∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:Ja q=>χ⁻¹)
         inv_involutive.bijective _ _ (fun _=>rfl)
     _≤_:= Jbj _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)

def ZU {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q

lemma UX {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(ZU u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:ZU u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [ZU,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]

lemma Vi {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤ZU u∧ZU u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩

def Wu {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= ZU x.2

lemma QI (Q:ℕ) :
   Injective (Wu (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [Wu,UX] at hd
 have hqr:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Units.val_injective
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl

lemma UL {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   Jt (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(ZU u:ℝ)):= by
 unfold Jt
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI ZU
 push_cast
 congr 1
 ring
open scoped Classical in

lemma Z6 (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),
       ‖JY a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (Wu (Q:=Q))
 have hs:∀ r∈s,0≤r∧r<1∧r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(Vi u).1,(Vi u).2,by
     rw [Wu,UX]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖Jt (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _=>Jaz a)
   _=∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (QI Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [UL]
     rfl
   _≤_:= VH s hQpos hs N a

lemma JaN {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
open scoped Classical in

def Jl (Q:ℕ)
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
open scoped Classical in

lemma Y3 {Q:ℕ}
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤Jl Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _=>hf q χ))
open scoped Classical in

lemma JaB {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   (Jl Q (fun q χ=>f q χ*g q χ))^2≤
     Jl Q (fun q χ=>f q χ^2)*
     Jl Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,Ja (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,Ja (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→Ja (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,Ja (q.val+1),w x*a x.1 x.2)=
       Jl Q a:= by
   rw [Fintype.sum_sigma]
   unfold Jl
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split_ifs <;> simp
 have h:=JaN univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _=>hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
open scoped Classical in

lemma Wz (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (Jl Q (fun _ χ=>‖JY a χ*JY b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=JaB (Q:=Q)
   (fun _ χ=>‖JY a χ‖) (fun _ χ=>‖JY b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (Z6 Q M a) (Z6 Q N b)
   (Y3 _ (fun _ _=>sq_nonneg _))
   ((Y3 _ (fun _ _=>sq_nonneg _)).trans (Z6 Q M a)))

lemma Wm {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=YI s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith only [h]

lemma V2 {q:ℕ} [NeZero q] {a b:ZMod q}
   (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ=>(t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le

lemma XP {q N:ℕ} [NeZero q] (u:ZMod q) :
   Jt (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,JI ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold Jt
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI
 push_cast
 congr 1
 ring

lemma W9 {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,JI ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=Wm univF θ (by omega:0<q)
     (fun _ _ _ _ hne m=>V2 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=Y8 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _=‖∑ u:(ZMod q)ˣ,Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,JY,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,XP]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _=>norm_nonneg _)
     _≤_:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=Up (Qz hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _=(sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _=_:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm

lemma UK (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _≤‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _≤w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:= by nlinarith only [hw0,hB]

lemma Jq:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)

lemma Jax {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=UK (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   Jq (by simp) hB N (fun n _=>by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact W9 hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (Jq (sub_leN N 1)) (by norm_num)) hB)

lemma Jaa {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (Jax hq hχ _).trans
         (mulRight_le
           (mulLeft_le (Jq (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]

lemma Jbx {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact W9 hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]

def Js {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)

lemma J7 {N:ℕ} (a:Fin N→ℂ):0 ≤ Js a:= sqrt_nonneg _

lemma Ws {N:ℕ} (a:Fin N→ℂ) :
   Js a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
open scoped Classical in

def Jz {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
open scoped Classical in

lemma Yq {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a) ≤ Js a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [Jz]
 split <;> simp
open scoped Classical in

lemma WO {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a)^2+Js (Jz (fun n=>¬p n) a)^2=
     Js a^2:= by
 rw [Ws,Ws,Ws,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [Jz,h]

lemma JbQ {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Js (Jz p a)*Js (Jz r b)+
     Js (Jz (fun m=>¬p m) a)*Js (Jz (fun n=>¬r n) b) ≤
     Js a*Js b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then Js (Jz p a) else Js (Jz (fun m=>¬p m) a))
   (fun z=>if z then Js (Jz r b) else Js (Jz (fun n=>¬r n) b))
 simp at h
 rw [WO,WO,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (J7 _) (J7 _))
   (mul_nonneg (J7 _) (J7 _))) (mul_nonneg (J7 a) (J7 b))).mp h

def JD (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))

lemma ZP (Q M N:ℕ):0 ≤ JD Q M N:= by
 unfold JD
 positivity

lemma Vb (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Jl Q (fun _ χ=>‖JY a χ*JY b χ‖) ≤
     JD Q M N*Js a*Js b:= by
 have h:=Wz Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(JD Q M N*Js a*Js b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,Ws,Ws]
   unfold JD
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (Y3 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (ZP _ _ _) (J7 _))
     (J7 _))).mp h
open scoped Classical in

lemma UZ {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,f q χ≤g q χ):Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
open scoped Classical in

lemma YU {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>f q χ+g q χ)=
     Jl Q f+Jl Q g:= by
 simp only [Jl,sum_add_distrib,mul_add]

def JT {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
open scoped Classical in

lemma Jbq {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (H:ℕ) :
   JT a b t χ=
     JT (Jz (fun m=>t m≤H) a) (Jz (fun n=>n.val<H) b) t χ+
     JY (Jz (fun m=>¬t m≤H) a) χ*
       JY (Jz (fun n=>n.val<H) b) χ+
     JT (Jz (fun m=>¬t m≤H) a) (Jz (fun n=>¬n.val<H) b) t χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [Jz,hm,hn,ht] <;> (try omega) ; ring
open scoped Classical in

lemma Jba {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (hb:∀ n,b n≠0→n.val=L) :
   JT a b t χ=
     JY (Jz (fun m=>L<t m) a) χ*JY b χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,Jz]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [Jz,he,ht] ; ring

lemma XY (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:Ja (q.val+1)) :=
     Jba a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (Vb Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (Yq _ _) (ZP _ _ _))
       (J7 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=Jz p a
   let a₁:=Jz (fun m=>¬p m) a
   let b₀:=Jz r b
   let b₁:=Jz (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,Jz,r] at hn
       split_ifs at hn with h;exacts [⟨hn,h⟩,absurd rfl hn]
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,Jz,r] at hn
       split_ifs at hn with h;exacts [absurd rfl hn,⟨hn,h⟩]
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= UZ (Q:=Q)
     (f:=fun _ χ=>‖JT a b t χ‖)
     (g:=fun _ χ=>‖JT a₀ b₀ t χ‖+
       ‖JY a₁ χ*JY b₀ χ‖+
       ‖JT a₁ b₁ t χ‖) (fun _ χ=>by
         rw [Jbq a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [YU,YU] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=Vb Q M N a₁ b₀
   have hpair:=JbQ p r a b
   have hcross:Js a₁*Js b₀ ≤ Js a*Js b :=
     mul_le_mul (Yq _ _) (Yq _ _)
       (J7 _) (J7 _)
   have hC:=ZP Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change Js a₀*Js b₀+Js a₁*Js b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*JD Q M N*
     (Js a₀*Js b₀+Js a₁*Js b₁) ≤ _ at hp
   push_cast
   linarith only [hsplit,h0,h1,hR,hp,hc]

lemma Jbp (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 apply XY Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩

lemma Vk (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp only [he,zero_mul] at hdm
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp only [he,mul_zero] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith only [hnX,hdm,hm]⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by linarith only [hnX,hdm])⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith only [hd1,hm1],
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; linarith only [h]⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl

def Jf {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:Ja q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)

lemma ZT {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold Jf
 calc
   _=∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):= by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he: p.1*p.2=n:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _=_:= by
     rw [Vk X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]

@[simp] lemma JbE {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f+g) χ=Jf X f χ+Jf X g χ:= by
 simp [Jf,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]

@[simp] lemma JbD {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f-g) χ=Jf X f χ-Jf X g χ:= by
 unfold Jf
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring

lemma Xw {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X mangoldt χ=
     Jf X (Jc U mangoldt) χ+
     Jf X (Jc V moebius*ArithmeticFunction.log) χ-
     Jf X (Jc V moebius*
       Jc U mangoldt*arithZeta) χ+
     Jf X ((moebius-Jc V moebius)*
       Jg U) χ:= by
 have h:=congrArg (fun f=>Jf X f χ) (Jbo U V)
 simpa only [JbE,JbD,Jg,mul_assoc] using h

lemma W8 {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):Js a ≤ sqrtR N*A:= by
 have hh:Js a^2 ≤ (N:ℝ)*A^2:= by
   rw [Ws]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (J7 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh

def Ze (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0

def Zi (U N:ℕ):Fin N→ℂ :=
 fun n=>(Jg U n.val:ℂ)

lemma QU (V M:ℕ) (m:Fin M) :
   ‖Ze V M m‖ ≤ 1:= by
 unfold Ze
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp

lemma QT (V M:ℕ) :
   Js (Ze V M) ≤ sqrtR M:= by
 simpa only [mul_one] using W8 (Ze V M)
   zero_le_one (QU V M)

lemma Qo (U N:ℕ) (n:Fin N) :
   ‖Zi U N n‖≤realLog N:= by
 rw [Zi,norm_real,norm_eq_absR,
   abs_of_nonneg (Qa _ _)]
 exact (Qb _ _).trans (Jq n.isLt.le)

lemma Qn (U N:ℕ) :
   Js (Zi U N) ≤ sqrtR N*realLog N:= by
 apply W8 _ _ (Qo U N)
 simpa using Jq (zero_leN N)

lemma U8 (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   Jl Q (fun _ χ=>‖JT
     (Jz p (Ze V M))
     (Jz r (Zi U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=Jbp Q M N k hk
   (Jz p (Ze V M))
   (Jz r (Zi U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*JD Q M N :=
   mul_nonneg (by positivity) (ZP _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((Yq _ _).trans (QT _ _)) hC
 · exact (Yq _ _).trans (Qn _ _)
 · exact J7 _
 · exact mul_nonneg hC (sqrt_nonneg _)

lemma Zq {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤n∧n≤N):=by simpa only [not_and,not_le,Finset.mem_Icc] using hn'
   have he:n=0:=by omega
   simpa [he] using hF

lemma WB {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega

lemma Uc {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     JT (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [ZT]
 rw [Zq (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul,Nat.div_zero,Order.lt_one_iff,Finset.Icc_eq_empty_of_lt,Finset.sum_empty,mul_zero])]
 have he:JT (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [←WB (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring

lemma Vh {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [Uc]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [Ze,hm,not_lt_of_ge hm]
 · simp [Ze,hm,lt_of_not_ge hm]

def Ym (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|

lemma Ja8 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:Ja q) :
   ‖Jf X f χ‖≤Ym X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

lemma WK (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤A) (hf:∀ n∈IccF 1 D,|f n|≤A) :
   Ym X (Jc D f)≤(D:ℝ)*A:= by
 have he:Ym X (Jc D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n≤D),|f n|:= by
   simp only [Ym,ZI,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n≤D)⊆IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (fun n=>n≤D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _=(((IccF 1 X).filter (fun n=>n≤D)).card:ℝ)*A:= by simp
   _≤(D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa only [Nat.card_Icc,add_tsub_cancel_right] using card_le_cardF hs)

lemma WL {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*ArithmeticFunction.log) χ‖ ≤
     Ym X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact Zq _ (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul]) _
 simp only [he]
 have h:=Jaa hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h

lemma WA {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     Ym X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact Zq _ (by simpa only [cast_zero] using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=Jbx hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h

lemma Q5 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V<n):(Jc U f*Jc V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤U
 · by_cases h2:p.2≤V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [ZI,h2]
 · simp [ZI,h1]

lemma Qm (U V n:ℕ) :
   |(Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt) n|≤realLog n:= by
 rw [mul_apply]
 calc
   _≤∑ p∈n.divisorsAntidiagonal,
       |Jc V (moebius:ArithmeticFunction ℝ) p.1*
         Jc U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _≤∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |Jc V (moebius:ArithmeticFunction ℝ) p.1|≤1:= by
       rw [ZI]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |Jc U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [ZI]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _=_:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]

lemma Qk (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):Jc D f=f:= by
 ext n
 by_cases hn:n≤D
 · simp [ZI,hn]
 · simp [ZI,hn,hf n (lt_of_not_ge hn)]

lemma Ja2 (X U:ℕ) :
   Ym X (Jc U mangoldt)≤(U:ℝ)*realLog U:= by
 apply WK
 · simpa using Jq (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (Jq (memIccF.mp hn).2)

lemma Jbf (X V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ))≤V:= by
 have h:=WK X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h

lemma XX (X U V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)≤(V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=Jc V (moebius:ArithmeticFunction ℝ)*
   Jc U mangoldt
 have he:Jc (V*U) f=f :=
   Qk _ _ (fun n hn=>Q5 V U n _ _ hn)
 change Ym X f≤_
 rw [←he]
 apply WK
 · simpa only [cast_mul,CharP.cast_eq_zero,Real.log_zero] using Jq (zero_leN (V * U))
 · intro n hn
   exact (Qm U V n).trans (Jq (memIccF.mp hn).2)

lemma JaZ {q:ℕ} (hq:1 < q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (Ja8 X (Jc U mangoldt) χ).trans
   (Ja2 X U)
 have h1:= (WL hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (Jbf X V) hL)
 have h2:= (WA hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)).trans
     (mulRight_le (XX X U V) hK)
 rw [Xw,Vh]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)

def JS {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:Ja q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))

lemma UQ {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:Ja q) :
   JS X D E a b χ=
     JT (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:JT
     (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT Jz
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold JS
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←WB (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]

lemma Jar {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
open scoped Classical in

lemma Uh (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*JD Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=U8 Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:Jz (fun _:Fin (X/D+1)=>True)
     (Zi U (X/D+1))=Zi U (X/D+1):= by
   funext n
   simp [Jz]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JT
       (Jz (fun m:Fin E=>D ≤ m.val) (Ze V E))
       (Zi U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [UQ X D E hD]
   rfl
 rw [he]
 exact h

lemma XQ {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:Ja q) :
   JS X 1 (X+1) a b χ=JS X 1 E a b χ:= by
 unfold JS
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp only [Nat.div_eq_of_lt hx,zero_add,Finset.range_one,Finset.sum_singleton,hb,cast_zero,zero_mul,mul_zero]

lemma Vg {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [ZT]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     JS X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold JS
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp only [Finset.mem_Ico,Order.lt_add_one_iff,Finset.mem_Icc]]
   apply sum_congr rfl
   intro m _
   rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [he,XQ X (2^k) hk _ _ (by simp)]
 exact Jar _ k

lemma Xv {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Vg X k hk]
 have hf:(fun m=>(((moebius-
       Jc V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
open scoped Classical in

lemma Jby {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,Jl Q (f i):= by
 induction s using Finset.cons_induction with
 | empty=>simp [Jl]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,YU,ih]

lemma WR {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]

lemma WN {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(Jg U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [VC hnle]
 rw [hz,mul_zero]

lemma VV {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
       JS X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Xv X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1<2^(j+1)∧U<X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1<2^(j+1)
 · exact WN X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact WR X U V (2^j) (2^(j+1)) (by omega) χ

lemma UD (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=UZ (Q:=Q)
   (f:=fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ‖) (fun _ χ=>by
         rw [VV X U V k hk]
         exact norm_sum_le _ _)
 rw [Jby] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact Uh Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)

lemma Y5 {a b:ℝ} (ha:0≤a) (hb:0≤b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith only [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]

lemma QW {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (Y5 hm hz) (Y5 hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _=(sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _=_:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]

lemma YB {a b x:ℝ} (ha:0≤a) (hb:0≤b)
   (hx:0≤x) (hab:a*b≤4*x) :
   sqrtR a*sqrtR b≤2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab

lemma Vl {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= YB hm hn hx hmn
 have hmt':= YB hm ht.le hx hmt
 have hnt':= YB hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t≤8*x:= by
   calc
     _=(sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _=((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:= by ring
     _≤(2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith only [hmt',hnt']) (by positivity) (by positivity)
     _=_:= by linarith only [sq_sqrt hx]
 have hc:m*sqrtR n+n*sqrtR m≤8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (QW hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))

lemma U9 (X T j:ℕ)
   (hleft:T+1<2^(j+1)) (hright:T<X/2^j) :
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:= by
 have hD:0<2^j:= pow_pos (by omega) _
 have hprod:(T+1)*2^j≤X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j≤X:= by nlinarith only [hprod]
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1)≤4*X:= by rw [hpow]; linarith only [hX,hdiv]
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   linarith only [hprod]
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)

def J1 (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)

lemma Yf (n:ℕ):0≤(harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le

lemma YK (Q X T:ℕ):0≤J1 Q X T:= by
 have hh:=Yf (Q^2)
 unfold J1
 positivity

lemma VB (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   JD Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       J1 Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=U9 X T j hleft hright
 apply Vl (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (Yf _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt

lemma WQ (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc T moebius)*
       Jg T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 apply (UD Q X T T k hk).trans
 let K:=((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ)
 have hK:0≤K:= mul_nonneg
   (mul_nonneg (by positivity) (YK _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=VB Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ)≤realLog (X+1:ℕ) :=
     Jq (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0≤realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1≤X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _≤K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (YK _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j)).card:ℝ)≤k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
open scoped Classical in

lemma Xk {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ≤g q χ) :
   Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
open scoped Classical in

lemma XM (Q:ℕ) {A:ℝ} (hA:0≤A) :
   Jl Q (fun _ _=>A)≤(Q:ℝ)^2*A:= by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0<d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0<(d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (Ja d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (Ja d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (Ja d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,A)≤_
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _=(d:ℝ)*A:= by field_simp
       _≤(Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d≤Q by dsimp [d]; omega)) hA
   _=_:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

def Jn (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K

lemma JP (n:ℕ):0≤realLog (n:ℝ):= by simpa using Jq (zero_leN n)

lemma ZB (Q X T:ℕ):0≤Jn Q X T:= by
 have hQ:=JP Q
 have hT:=JP T
 have hX:=JP (X+1)
 have hTT:=JP (T*T)
 unfold Jn
 positivity

lemma XN {q Q:ℕ} (hqQ:q≤Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (Jq hqQ)))
   (Yf _) (sqrt_nonneg _)

lemma UI {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖:= by
 rw [Vh]
 apply (JaZ hq hχ X T T).trans
 apply add_le_add_left
 unfold Jn
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (XN hqQ)
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)
 · exact mulLeft_le (XN hqQ)
     (mul_nonneg (cast_nonneg _) (JP _))

lemma QH (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun q χ=>if 1<q.val+1 then
     ‖Jf X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have h:=Xk (Q:=Q)
   (f:=fun q χ=>if 1<q.val+1 then ‖Jf X mangoldt χ‖ else 0)
   (g:=fun _ χ=>Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖) (fun q χ hχ=>by
     by_cases hq:1<q.val+1
     · rw [if_pos hq]
       exact UI hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (ZB _ _ _) (norm_nonneg _))
 rw [YU] at h
 exact h.trans (add_le_add (XM _ (ZB _ _ _))
   (WQ Q X T k hk))

lemma Jch {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive):χ≠1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega

lemma Jaw {q:ℕ} (X:ℕ) (χ:Ja q) :
   Zf (X:ℝ) χ=Jf X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [Zf,Jf,floor_natCast,he,mul_comm]
open scoped Classical in

lemma VJ (X:ℕ) {q:ℕ} (hq:1<q) :
   Jx (X:ℝ) q=
     ∑ χ∈(univF:Finset (Ja q)).filter DirichletCharacter.IsPrimitive,
       ‖Jf X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [Jh,if_neg (Jch hq (mem_filter.mp hχ).2),
   sub_zero,Jaw]

lemma Xb {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
open scoped Classical in

lemma Vz (Q X T k R:ℕ) (hR:1≤R)
   (hk:X+1≤2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R<d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R<q.val+1 then Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,Xb]
 rw [he,mul_sum]
 apply le_trans (b:=Jl Q (fun q χ=>if 1<q.val+1 then
   ‖Jf X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R<q.val+1
   · have hq1:1<q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←VJ X hq1]
     have hrq:(R:ℝ)≤q.val+1:=by exact_mod_cast hq.le
     calc
       _≤((q.val+1:ℕ):ℝ)*(Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (Vp _ _) (cast_nonneg _))
       _=_:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact QH Q X T k hk

lemma Xa {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   Jn Q X T ≤ Jn P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (Jq hQP))
     (by have h:=JP Q; positivity) (sqrt_nonneg _)
 unfold Jn
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (JP _)))

def JZ (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)

lemma WI (Q:ℕ):0<JZ Q:= by
 unfold JZ
 have h:=JP (Q^2)
 linarith only [h]

lemma Jcf {q Q:ℕ} (hqQ:q≤Q) :
   (harmonic (q^2):ℝ)≤JZ Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (Jq (Nat.pow_le_pow_left hqQ 2)))

def Jw (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*Jn Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)

lemma Qg (Q X T R k:ℕ) :
   0≤Jw Q X T R k:= by
 have hs:=ZB Q X T
 have hh:=(WI Q).le
 have hl:=JP (X+1)
 unfold Jw
 positivity

lemma VD (Q X T D:ℕ) (hD:1≤D) (hQ:2*D≤Q) :
   J1 (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X):= by
 let H:=JZ Q
 have hH:0≤H:= (WI Q).le
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hQr:2*(D:ℝ)≤Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (Jcf hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _=_:= by ring
 unfold J1
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _=_:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring

lemma Xn (Q X T k D:ℕ) (hD:1≤D)
   (hQ:2*D≤Q) (hk:X+1≤2^k) :
   (∑ d∈IocF D (2*D),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     Jw Q X T D k:= by
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hdq:((2*D:ℕ):ℝ)≤Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith only [hdq,show (0:ℝ)≤((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*Jn (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*Jn Q X T):= by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*Jn Q X T :=
       mulLeft_le (Xa hQ X T) (sq_nonneg _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*Jn Q X T :=
       mulRight_le hsq (ZB _ _ _)
     _=_:= by push_cast; ring
 have hbilin:=VD Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 have h:=(Vz (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold Jw
 ring

lemma WH (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤R) (hRD:R≤D) :
   Jw Q X T D k≤Jw Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0<R by omega))
     (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 unfold Jw
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)

lemma JbP {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm

lemma Ja4 (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*Jw (2^(r+n)) X T (2^r) k:= by
 rw [JbP]
 calc
   _≤∑ _j∈rangeF n,Jw (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (Xn (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact WH _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:= by simp

lemma Wg (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r≤2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1≤2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=V9 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (Ja4 X T k r n hk)) (sq_nonneg _)) le_rfl

lemma Yy (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (Wg X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _

lemma JaH (x:ℝ) (q:ℕ) :
   (Jr x q:ℝ)≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (Jr x q:ℝ) ≤
   ((⟨(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤_
   calc
     _≤|Zd mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (Ja6 ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le

lemma QV (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _=>JaH x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _=|x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:= mulLeft_le (Qr Q) (abs_nonneg _)

lemma WS {x:ℝ} (hx:0≤x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (QV x Q).trans
 apply add_le_add le_rfl
 have h1:0≤x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith only [h]
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))

def Jaq:Prop :=
 ∀ A B:ℝ,0<A → 0<B → ∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x → ∀ d:ℕ,0<d → (d:ℝ)≤(realLog x)^B →
     ∀ χ:Ja d,χ.IsPrimitive →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A)
open scoped Classical in

lemma Jab {x M:ℝ} (hM:0≤M) {d:ℕ} (hd:0<d)
   (h:∀ χ:Ja d,χ.IsPrimitive → ‖Jh x χ‖≤M) :
   Jx x d/(d.totient:ℝ)≤M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0<(d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (Ja d)=d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _≤∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,M:= by
     exact sum_le_sum (fun χ hχ=>h χ (mem_filter.mp hχ).2)
   _≤∑ _χ:Ja d,M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>hM)
   _=_:= by simp [hcard,mul_comm]

lemma JaS {x M:ℝ} (hM:0≤M) (R:ℕ)
   (h:∀ d:ℕ,0<d → d≤R → ∀ χ:Ja d,
     χ.IsPrimitive → ‖Jh x χ‖≤M) :
   (∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))≤(R:ℝ)*M:= by
 calc
   _≤∑ _d∈IccF 1 R,M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0,hdR⟩:= memIccF.mp hd
     exact Jab hM (by omega) (h d (by omega) hdR)
   _=_:= by simp

def J8 (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1

lemma VR:Monotone J8:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1

lemma Wn {x:ℝ} (hx:1≤x) :
   x<((2^(J8 x):ℕ):ℝ)∧((2^(J8 x):ℕ):ℝ)≤2*x:= by
 have hf:0<⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold J8
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
       (floor_le (by linarith only [hx]))
   push_cast at hh
   linarith only [hh]

lemma Ya {X:ℕ} (hX:2≤X) :
   realLog (X+1:ℕ)≤2*realLog (X:ℝ):= by
 have hx:(2:ℝ)≤X:= by exact_mod_cast hX
 calc
   _≤realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith only [hx])
   _=_:= by rw [log_powR]; ring

lemma YA {X:ℕ} (hX:2≤X) (hL:1≤realLog (X:ℝ)) :
   X+1≤2^(J8 (X+1:ℕ)) ∧
     (J8 (X+1:ℕ):ℝ)≤6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (Wn (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤X+1))).1.le
 · rw [J8,floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2≤realLog 2:= by linarith only [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2≤4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= Ya hX
     nlinarith only [hL,hl2,h]
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith only [hL,hd,hn]

lemma UE {Q X T:ℕ} (hX:2≤X)
   (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
   Jn Q X T≤32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0≤L:= by dsimp [L,x]; linarith only [hL]
 have htX:(T:ℝ)≤x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ)≤1))
 have htL:realLog (T:ℝ)≤L:= Jq (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ)≤L:= Jq hQX
 have hxxL:realLog (X+1:ℕ)≤2*L:= Ya hX
 have hqroot:sqrtR Q≤2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q)≤4*x^(1/4:ℝ)*L:= by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith only [hL,hqL])
       (by have hh:=JP Q; linarith only [hh]) (by positivity)
     _=_:= by ring
 have ht2:((T*T:ℕ):ℝ)≤x^(1/8:ℝ):= by
   calc
     _=(T:ℝ)^2:= by push_cast; ring
     _≤(x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _=_:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ)≤2*L:= by
   calc
     _=2*realLog (T:ℝ):= by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:= by linarith only [htL]
 have he1:x^(1/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T≤x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (JP _) (by positivity)
     _≤_:= mulLeft_le (by dsimp [L,x] at *; nlinarith only [hL]) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _=16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _=_:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold Jn
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 linarith only [h1,h2,h3,mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]

lemma QM {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   JZ Q≤3*realLog (X:ℝ):= by
 unfold JZ
 rw [cast_pow,log_powR]
 have h:= Jq hQ
 norm_num only [Nat.cast_ofNat]
 linarith only [h,hL]

lemma XA {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   sqrtR (JZ Q)≤2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (QM hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith only [hL])).mpr
 nlinarith only [hL]

lemma JbK {x L a b c:ℝ} (hx:0<x) (hL:0<L)
   (h:L^a≤x^b):x^(1-b)*L^c≤x*L^(c-a):= by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _=_:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]

lemma ZX {x L a b a' b' c:ℝ}
   (hx:1≤x) (hL:1≤L) (h:L^a≤x^b) (ha:a'≤a) (hb:b≤b') :
   x^(1-b')*L^c≤x*L^(c-a') :=
 JbK (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))

lemma YO (a:ℝ) {s:ℝ} (hs:0<s) :
   ∀ᶠ x:ℝ in atTop,(realLog x)^a≤x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith only [hx]:0≤x) _),one_mul] using h

lemma Qh {Q X T R k:ℕ} {A:ℝ}
   (hA:0<A) (hX:2≤X) (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*realLog (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   Jw Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤L:= hL
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10)≤1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith only [hA])
 have hQweak:(Q:ℝ)≤4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= ZB Q X T
 have hHnonneg:= (WI Q).le
 have hshort:= UE hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2≤x*L^(-A-3):= by
   convert ZX (c:=2) hx1 hL1 hpower
     (show A+5≤A+10 by linarith only []) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*Jn Q X T≤256*x*L^(-A-3):= by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _=256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:= by linarith only [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ)≤84*L^3:= by
   calc
     _≤(6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith only [hL,hk]
       · exact Ya hX
     _=_:= by ring
 have hRpos:0<(R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):= by
   calc
     _≤4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _=4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have habs2:x^(31/32:ℝ)*L≤x*L^(-A-6):= by
   convert ZX (c:=1) hx1 hL1 hpower
     (show A+7≤A+10 by linarith only []) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact XA hQX hL
     _=32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:= by linarith only [habs2]
 have hb3:4*(Q:ℝ)*JZ Q*sqrtR X≤48*x*L^(-A-6):= by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact QM hQX hL
     _=48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _=_:= by rw [hh]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)≤7056*x*L^(-A-3):= by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith only [hbracket]) (by positivity) (by positivity)
     _=_:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold Jw
 change _≤8000*x*L^(-A-3)
 linarith only [hshortTotal,hlarge,mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]

lemma VK {A:ℝ} (hA:0<A) {X:ℕ}
   (hX:16≤X) (hL:2≤realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*realLog (X:ℝ) ∧
     (k:ℝ)≤6*realLog (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= J8 (X+1:ℕ)
 let r:ℕ:= J8 (L^B)
 let m:ℕ:= J8 y
 have hx16:(16:ℝ)≤x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1≤x:= by linarith only [hx16]
 have hx:0<x:= by linarith only [hx1]
 have hL1:1≤L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0<L:= by linarith only [hL1]
 have hB:0<B:= by dsimp [B]; linarith only [hA]
 have hLB:1≤L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B)≤1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤x^(1/2:ℝ):= by
   calc
     _≤x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _=x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _≤_:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B=-A-10:= by dsimp [B]; ring
 have hyeq:y=2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B≤y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _=(L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _≤x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _≤y:= by dsimp [y]; linarith only [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1≤y:= hLB.trans hLy
 have hry:r ≤ m:= VR hLy
 have hrbounds:= Wn hLB
 have hmbounds:= Wn hy1
 have hsqrt:4*x^(1/2:ℝ)≤x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith only [hx16]
   linarith only [hs]
 have hymX:2*y≤x:= by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _≤_:= hsqrt
 have hmX:2^m≤X:= by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y≤(X+1:ℕ):= by
   have hy0:0≤y:= by positivity
   have hyx:y≤x:= by linarith only [hymX,hy0]
   push_cast
   change y≤x+1
   linarith only [hyx]
 have hmk:m≤k:= VR hymk
 have hkbounds:= YA (show 2≤X by omega) (show 1≤realLog (X:ℝ) by linarith only [hL1])
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _≤2*y:= hmbounds.2
     _=_:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ)≤k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh

lemma UR {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   VK hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans hcover
 have hH:(harmonic P:ℝ) ≤ 2*L:= U1 hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf P]
 have hsmallR:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply JaS (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (hsmallR.trans (mulRight_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hhi:= Qh hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (Qg _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ J8 (X+1:ℕ):= by
     unfold J8
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (J8 (X+1:ℕ):ℝ)).trans
     (YA (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= Jq hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _ ≤ _:= by
       have hsx:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le hsx (by norm_num:(0:ℝ) ≤ 24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity) (by positivity)
 have hfinite:= Yy X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))+
   (n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 linarith only [hsmallTotal,hhighTotal,hcost]

lemma Uv {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith only [hX16]
 have hX0:(0:ℝ) < X:= by linarith only [hX1]
 have hfloor:(X:ℝ) ≤ x:= floor_le hx
 have hceil:x < (X:ℝ)+1:= lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith only [hL]
 have hL0:0 < L:= by linarith only [hL1]
 have hloglo:L ≤ realLog x:= log_le_log hX0 hfloor
 have hlogx0:0 < realLog x:= hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith only [hceil])
     _ ≤ _:= Ya (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith only [hX1,hceil])
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith only [hA])) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith only [hA])
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith only [hX16]
     linarith only [hs]
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= UR hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= U1 hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert ZX (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith only []) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= WS hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf Q]
   linarith only [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith only [hlogx0])
       (by linarith only [hloghi]) (by linarith only [hA])
     _ = _:= by
       rw [Real.div_rpow (by linarith only [hlogx0]:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring

lemma Wy (hs:Jaq):Wr:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith only [hA]) (by linarith only [hA])
 refine ⟨A+10,by linarith only [hA],(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (YO (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply Uv hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith only [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex

def Jd {q:ℕ} [NeZero q] (χ:Ja q):ℂ → ℂ :=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction

def Zm {q:ℕ} [NeZero q]
   (χ:Ja q) (s:ℂ):ℂ :=
 -deriv (Jd χ) s/Jd χ s

lemma WG {q:ℕ} [NeZero q]
   (χ:Ja q):Differentiable ℂ (Jd χ):= by
 unfold Jd
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ

lemma YV {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1 ≤ s.re) :
   Jd χ s≠0:= by
 unfold Jd
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

lemma WF {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:Jd χ s≠0) :
   AnalyticAt ℂ (Zm χ) s:= by
 have h:= (WG χ).analyticAt s
 exact h.deriv.neg.div h hs

lemma V5 {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   Zm χ s =
     LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):= by
 have hs1:s≠1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s /
     LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:Ja q) (.inr hs1) hs.le
   simp only [Zm,Jd,↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁,update_of_ne hs1]
   change -((s-1)*deriv (charL (1:Ja q)) s +
     charL (1:Ja q) s) /
     ((s-1)*charL (1:Ja q) s)=_
   field_simp
   ring
 · simp [Zm,Jd,hχ]

def Zw (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))

lemma YW {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith only [hs]
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)

lemma U2 {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (_hD:0≤D)
   (_hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖Zw A u s‖≤D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu).const_mul D
 calc
   _≤∫ t in Ioi u,D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re=-s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _=_:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu]
     ring_nf

lemma JaI {A:ℝ → ℂ} {u:ℝ} (hu:0≤u) (s:ℂ) :
   Zw A u s=mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:= Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw [he]
 unfold Zw
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring

lemma JbB {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (Zw A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤D:= by
   intro t
   by_cases ht:u<t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ=>t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re<0) hbot (by simp:-s.re-1<(-s).re)
 have he:Zw A u=fun z=>mellin B (-z):= funext (JaI hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset

lemma Jac {f:ℕ → ℂ} {q:ℕ} (hq:0<q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈range N,f n‖≤q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,(1:ℝ):= sum_le_sum (fun n _=>hb n)
       _=N:= by simp
       _≤q:= by exact_mod_cast hN.le
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma VS {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1),χ i)=0 at hz
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:= hz

lemma Jah {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (N:ℕ):‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤q+1:= by
 have hr:= Jac (NeZero.pos q)
   (f:= fun n=>χ (n:ZMod q)) (by intro n; simp)
   (VS hχ) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑ n∈range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp only [zero_add,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero]
 rw [he] at hr
 calc
   _=‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _≤‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _≤q+1:= add_le_add hr (χ.norm_le_one _)

def Je (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t

lemma Zv (f:ℕ → ℂ) (c:ℂ) :
   Measurable (Je f c):= by
 exact ((measurable_of_countable (fun N:ℕ=>∑ n∈Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)

def JC (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*Zw (Je f c) 1 s

lemma YS {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (JC f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (JbB zero_lt_one hD (Zv f c) hb hs))

lemma ZY {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,‖f n‖≤1) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:1<s.re) :
   JC f c s=LSeries f s-c/(s-1):= by
 have hO:(fun n=>∑ k∈Icc 1 n,‖f k‖) =O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _))]
   calc
     _≤∑ _k∈Icc 1 n,(1:ℝ):= sum_le_sum (fun n _=>hf n)
     _≤|(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= YW zero_lt_one hD (Zv f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1<t) :
     (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     Je f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [Je]
   rw [sub_mul,mul_assoc c,ht1]
   ring
 have hs0:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=-(s-1):= by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [JC,Zw]
 field_simp [hs0]
 ring

lemma Q6 {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ) :
   ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]

lemma JbZ {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤N)
   {s:ℂ} (hs:0<s.re) :
   ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hs0:s≠0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1)=-s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa only [Set.mem_Icc,cast_one] using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ)=IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Q6 hf]
   ring
 simp only [cast_one,ofReal_natCast,ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,Q6 hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs=>rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring

lemma Uy {N:ℝ} (hN:1≤N) (s:ℂ) :
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ)∉Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=1-s:= by ring
   rw [he]
   field_simp

lemma X4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤D) (hb:∀ t,1<t → ‖Je f c t‖≤D)
   {N:ℕ} (hN:1≤N) {s:ℂ} (hs:0<s.re) :
   JC f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
     Je f c N*(N:ℂ)^(-s) +
     s*Zw (Je f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= YW zero_lt_one hD (Zv f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp only [Set.mem_Icc,cast_nonneg,and_true,not_le,zero_lt_one]))
 have hiA:IntervalIntegrable (fun t:ℝ=>Je f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,Je f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [Je]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= JbZ hf hN hs
 rw [hint,←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= Uy hNR s
 simp only [ofReal_natCast] at hc
 dsimp [JC,Zw]
 rw [hab]
 simp only [Je,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring

lemma Jbt {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0<ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith only [hε])
 calc
   _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ)≤n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ)≤N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ)=((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):= by simpa only [one_mul] using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _≤_:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _≤_:= mulRight_le (hsumm.sum_le_tsum _ (fun n _=>rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)

lemma QD {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith only [hs])
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith only [hε]:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith only []) hε.le

lemma Qc {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤D)
   (hb:∀ t,1≤t → ‖Je f c t‖≤D)
   (hε:0<ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖JC f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith only [hε1,hs]
 have hhalf:1/2 ≤ s.re:= by linarith only [hε1,hs]
 have htail:= U2 hNP hD (Zv f c)
   (fun t ht=>hb t (hNR.trans ht.le)) hs0
 have hboundary:‖Je f c N*(N:ℂ)^(-s)‖≤D*(N:ℝ)^(-s.re):= by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖Je f c N*(N:ℂ)^(-s)‖ +
     ‖s*Zw (Je f c) N s‖≤2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     linarith only [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith only [hs]
   calc
     _≤D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):= by linarith only [hD,hNs]
       linarith only [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _≤_:= by linarith only [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa only [one_mul] using QD hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith only [hε])
 rw [X4 hf0 hD (fun t ht=>hb t ht.le) hN hs0]
 calc
   _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖Je f c N*(N:ℂ)^(-s)‖ +
       ‖s*Zw (Je f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= by
     calc
       _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s) +
            s*Zw (Je f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= norm_sub_le _ _
       _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s)‖ +
            ‖s*Zw (Je f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _≤_:= by
         have htri:= norm_sub_le (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (Je f c N*(N:ℂ)^(-s))
         linarith only [htri]
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (Jbt hf hε hs hN) hsmall) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith only [hp,divRight_le hp hε.le]
   _=_:= by ring

lemma Zx {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖JC f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (fun n => rpow_nonneg n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith only [hD,norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:B ≤ (N:ℝ):= le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith only [hB,this]
 have hcut:= Qc hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; linarith only [hD,hBN,norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith only [hN2]:0 ≤ B)]; ring

def JA (f:ℕ → ℂ) (n:ℕ):ℂ:= if n=0 then 0 else f n

lemma ZW (f:ℕ → ℂ):JA f 0=0:= by simp [JA]

lemma J5 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
   ‖JA f n‖≤1:= by
 by_cases hn:n=0 <;> simp [JA,hn,hf]

lemma Wj (f:ℕ → ℂ) (N:ℕ) :
   ∑ n∈Icc 1 N,JA f n=∑ n∈Icc 1 N,f n:= by
 apply sum_congr rfl
 intro n hn
 simp [JA,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma Yv (f:ℕ → ℂ) (s:ℂ) :
   LSeries (JA f) s=LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [JA,hn]

lemma ZZ {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (t:ℝ) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) 0 t‖≤q+1:= by
 simpa [Je,Wj] using Jah hχ ⌊t⌋₊

lemma Z8 {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun _=>1)) 1 t‖≤1:= by
 simp only [Je,Wj,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ)≤t by linarith only [ht])
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith only [this]

lemma ZO {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re) :
   JC (JA (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:= by
 let f:= JA (fun n=>χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (JC f 0) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (YS (by positivity:(0:ℝ)≤q+1)
     (fun t _=>ZZ hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0<s.re} :=
   fun s _=>(differentiable_LFunction hχ).analyticAt s
 have he:JC f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   rw [ZY (J5 (fun n=>χ.norm_le_one _))
     (by positivity:(0:ℝ)≤q+1) (fun t _=>ZZ hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [Yv,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs

lemma UW {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 rw [ZO hχ (by linarith only [hε1,hs])] at he
 convert he using 1
 congr 3
 ring

lemma Z3 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (JC f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith only [hs,hz,hd]
 have hd:DiffContOnCl ℂ (JC f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (YS hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith only [hε1,this])).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖JC f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     linarith only [hε1,this,norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith only [hD,hnorm]) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring

lemma QZ {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤M)
   (hr:0<r) (hz:0≤z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (N:ℕ) :
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤M*(z/r)^N/(1-z/r):= by
 have hρ:0≤z/r:= div_nonneg hz hr.le
 have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):= by rw [div_pow]; ring
     _=_:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
 calc
   _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _=_:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

lemma VE {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0≤M) (hr:0<r) (hz:1<z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (ha0:1-R≤a 0)
   (ha:∀ n,-R≤a n) (hN:1≤N)
   (hvalue:(∑' n:ℕ,a n*z^n)≤R/(z-1))
   (htail:M*(z/r)^N/(1-z/r)≤1/2) :
   (z-1)/2≤R*z^N:= by
 have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp only [hn,↓reduceIte,zero_sub]
     linarith only [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _=>heach n)
 have hzero:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:= by simp [show 0<N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= QZ hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith only [this]
 have hs:Summable (fun n:ℕ=>a n*z^n):= by
   have hρ:0≤z/r:= by positivity
   have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _=M*(z/r)^n:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2≤R/(z-1)+R*(∑ n∈range N,z^n):= by linarith only [hvalue,hsum,ht,hdecomp]
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:= by
   rw [mul_assoc R,hgeom]
   ring
 rw [hid] at hv
 linarith only [hv]

def Jp (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma Qt {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z|<r) :
   HasSum (fun n=>Jp H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n=>((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Jp]
 have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]

lemma VY {H:ℂ → ℂ} {r M:ℝ} (hr:0<r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈Metric.sphere 2 r,‖H s‖≤M) (n:ℕ) :
   |Jp H n|≤M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ)≠0:= by positivity
 calc
   _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp only [Complex.norm_mul,norm_pow,norm_neg,norm_one,one_pow,norm_inv,RCLike.norm_natCast,one_mul]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _=_:= by field_simp

lemma Xc (R:ℝ) (n:ℕ) :
   Jp (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:= by
 unfold Jp
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:= by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _=_:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]

lemma XB {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   Jp (fun s=>F s-G s) n=Jp F n-Jp G n:= by
 unfold Jp
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in

lemma WU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ) :
   0 ≤ Jp (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold Jp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in

lemma XU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (ha1:1≤a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) :
   1≤(LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1=a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in

lemma WT {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n,0≤a n) (ha1:1≤a 1)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ Jp H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= XU ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith only [h]
 · intro n
   unfold Jp
   rw [he.iteratedDeriv_eq]
   change -R ≤ Jp (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [XB hL hP,Xc]
   linarith only [WU ha hc n]

lemma JaW {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q)
   (hz:1<z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (ha0:1-R≤a 0) (ha:∀ n,-R≤a n)
   (hv:(∑' n:ℕ,a n*z^n)≤R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε)≤R:= by
 have hQ0:0<Q:= by linarith only [hQ]
 have hQ1:1≤Q:= by linarith only [hQ]
 have hlogQ:0<realLog Q:= log_posR (by linarith only [hQ])
 have hz0:0<z:= by linarith only [hz]
 have hlogz:0<realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q≤(N:ℝ):= le_ceil _
 have hNhi:(N:ℝ)<60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1≤N:= by
   have:0<(N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1≤N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤z/(3/2):= by positivity
 have hρ1:z/(3/2)≤5/6:= by linarith only [hz1]
 have hlogρ:realLog (5/6:ℝ)≤-(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5/6)
   linarith only [this]
 have hdecay:(z/(3/2))^N≤Q^(-10:ℝ):= by
   calc
     _≤(5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _=Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<5/6)]
     _≤Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ)≤N:= cast_nonneg N
       linarith only [hNlo,mulRight_le hlogρ hN0]
     _=_:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:= by
   have hden:0<1-z/(3/2):= by linarith only [hρ1]
   have hpow:Q^4*Q^(-10:ℝ)≤Q⁻¹:= by
     calc
       _=Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _≤Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _=Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤A/Q:= by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _≤A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _=_:= by rw [div_eq_mul_inv]
   have hAQ:A/Q≤1/12:= (div_le_iff₀ hQ0).mpr (by linarith only [hQA])
   apply (div_le_iff₀ hden).mpr
   linarith only [hρ1,hp,hAQ]
 have hres:= VE (by positivity:(0:ℝ)≤A*Q^4)
   (by norm_num:(0:ℝ)<3/2) hz (by linarith only [hρ1]:z<3/2) hb ha0 ha hN hv htail
 have hzpow:z^N≤z*Q^ε:= by
   have hlogz':60*realLog z≤ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith only [hzε,this]
   calc
     _=Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _≤Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       linarith only [h1,h2]
     _=_:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0≤R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith only [hz,hres,this]
 have hres':(z-1)/2≤R*(z*Q^ε):= hres.trans (mulLeft_le hzpow hR)
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ)<2*z)).mpr
 linarith only [hres']

def JB:ℂ → ℂ :=
 JC (JA (fun _=>1)) 1

lemma Yn {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ JB s :=
 YS zero_le_one (fun _ ht=>Z8 ht.le) hs

lemma Uf {s:ℂ} (hs:1<s.re) :
   JB s=riemannZeta s-1/(s-1):= by
 rw [JB,ZY (J5 (by simp))
   zero_le_one (fun _ ht=>Z8 ht.le) hs,Yv]
 rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]

lemma Uq {s:ℂ} (hs:0<s.re) :
   LFunctionTrivChar₁ 1 s=(s-1)*JB s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0<s.re} :=
   fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*JB s+1) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (Yn hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ=>(s-1)*JB s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   have hz1:z≠1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     Uf hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs

lemma VU {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   JB s=riemannZeta s-1/(s-1):= by
 have h:= Uq hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1≠0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h

lemma Y7 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖JC f c s‖≤‖c‖+‖s‖*D/s.re:= by
 have h:= U2 zero_lt_one hD (Zv f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _≤‖c‖+‖s*Zw (Je f c) 1 s‖:= norm_add_le _ _
   _≤‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _=_:= by ring

lemma Yu {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa only [dist_eq_norm,norm_ofNat,sub_add_cancel] using norm_add_le (s - 2) (2 : ℂ)
 norm_num at hr hn
 constructor <;> linarith only [hd,hr,hn]

lemma Yw {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖JB s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have h:= Y7 zero_le_one (fun _ ht => Z8 ht.le) hp
 change ‖JB s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith only [hre,hnorm])
 linarith only [h,hq]

lemma Yj {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have hb:= Y7 (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => ZZ hχ t) hp
 rw [ZO hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith only [hre,hnorm,cast_nonneg (α:=ℝ) q]

def J3 (P:ℂ → ℂ) (s:ℂ):ℂ :=
 JB s*P s+dslope P 1 s

lemma VF {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re}) :
   DifferentiableOn ℂ (J3 P) {s:ℂ | 0<s.re}:= by
 have hs:{s:ℂ | 0<s.re}∈𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ JB {s:ℂ | 0<s.re} :=
   fun s hs=>(Yn hs).differentiableWithinAt
 exact (hz.mul hP).add hd

lemma Y6 {P:ℂ → ℂ} {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   J3 P s=riemannZeta s*P s-P 1/(s-1):= by
 rw [J3,VU hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring

lemma V3 {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (J3 P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖J3 P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (Yu hs).1
   linarith only [this]
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith only [hdist,hz',hs']
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases hs1:s = 1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (VF hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖JB s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact Yw hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open ArithmeticFunction
open scoped ComplexOrder

def JF (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ,f (p^k)=g (p^k)

lemma JF.refl (p:ℕ) (f:ArithmeticFunction ℂ):JF p f f:= fun _=>rfl

lemma JF.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:JF p f f') (hg:JF p g g'):JF p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]

lemma Q7 {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k)=1:= by
 simp [hp.ne_zero]

lemma XL {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:= by
 cases k with
 | zero=>simp
 | succ k =>
   have hn:p^(k+1)≠1:= by
     have h:1<p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]

lemma Zy {q p:ℕ} (χ:Ja q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]

lemma Yh {f g:ArithmeticFunction ℂ}
   (hf:∀ n,0≤f n) (hg:∀ n,0≤g n) (n:ℕ):0≤(f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _=>mul_nonneg (hf x.1) (hg x.2))

def JX {q r:ℕ}
   (χ:Ja q) (ψ:Ja r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma YQ {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   (JX χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))

lemma U5 {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   JX χ ψ=JX ψ χ:= by
 unfold JX
 rw [ArithmeticFunction.pmul_comm]
 ring

lemma U4 {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0) :
   JF p (JX χ ψ) ψ.zetaMul:= by
 have hf:JF p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [Zy χ hp,hχ,XL hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,←mul_pow,zero_mul,XL hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,JX,zetaMul] using h

lemma QQ {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1) :
   JF p (JX χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:JF p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [Zy χ hp,hχ,one_pow,Q7 hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,Zy χ hp,hχ,one_pow,one_mul]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h

lemma Jak {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=-1) (hψ:ψ (p:ZMod r)=-1) :
   JF p (JX χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:JF p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [Zy ψ hp,Zy χ hp,hχ,hψ]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,Q7 hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (JF.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta=χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h

lemma JaM {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0≤JX χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤JX χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [U4 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [QQ χ ψ hp h1 k]
     exact Yh (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [U5 χ ψ,U4 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [U5 χ ψ,QQ ψ χ hp h1 k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [Jak χ ψ hp hm hm' k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(YQ χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     prod_nonneg (fun p hp'=>hp p (prime_of_mem_primeFactors hp') _)
section

lemma Jcc {q:ℕ} {χ:Ja q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma XI {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {x:ℝ} (hx:0<x) :
   (JC f c x).im=0:= by
 have hi:= YW zero_lt_one hD (Zv f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(Zw (Je f c) 1 x).im=0:= by
   unfold Zw
   change RCLike.im (∫ t in Ioi (1:ℝ),Je f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (Je f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(Je f c t).im=0:= by simp [Je,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [JC,mul_im,hc,he]

lemma ZH {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←ZO hχ hx]
 apply XI _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _=>ZZ hχ t) hx
 intro n
 simp only [JA]
 split_ifs <;> simp [Jcc hχ2]

lemma ZJ {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma Wf {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

lemma WE {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]

lemma UB {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (ZJ χ hs),Wf χ hs,WE hs]
open scoped ComplexOrder in

lemma Vc {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [UB χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma Qd {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (Vc hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using ZH hχ hχ2 (x:=1) zero_lt_one

lemma WW {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(Qd hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using ZH hχ hχ2 (hβ.trans_le hx.1)
end
section

def JO {q r:ℕ} (χ:Ja q)
   (ψ:Ja r):Ja (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)

lemma JaJ {q m:ℕ} (χ:Ja q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h

lemma Jbd {q r n:ℕ} (χ:Ja q)
   (ψ:Ja r):JO χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [JO,MulChar.mul_apply,JaJ _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr=>hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma Jbv {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (JO χ ψ)^2=1:= by
 simp [JO,mul_pow,←map_pow,hχ,hψ]

lemma Vd {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   JO χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _=_:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc

lemma YL {q r:ℕ} (χ:Ja q)
   (ψ:Ja r) :
   toArithmeticFunction (JO χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp only [hn,ArithmeticFunction.map_zero]
 · rw [pmul_apply]
   simp only [toArithmeticFunction,Jbd,coe_mk,hn,↓reduceIte]
end
section
open scoped ComplexOrder in

lemma YX {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= J3 P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= V3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=J3 P s from rfl,Y6 (by linarith only [hs]) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= WT ha ha1 hac he
 have hz:1<2-β:= by linarith only [hβ1]
 have hz0:0<2-β:= by linarith only [hz]
 have hzr:2-β<(3/2:ℝ):= by linarith only [hβ]
 have hv:(∑' n:ℕ, Jp H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(Qt hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith only [hzr]
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hz,this]
   rw [show (2-(2-β):ℝ)=β by ring]
   change (J3 P β).re≤_
   rw [Y6 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|Jp H n|≤(A*Q^4)/(3/2)^n:= by
   apply (VY (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= JaW (ε:=ε) hA hQ hQA hz (by linarith only [hβ]) (by linarith only [hβε]) hn
   (by simpa only [Jp,pow_zero,Nat.factorial_zero,cast_one,inv_one,mul_one,iteratedDeriv_zero,one_mul,tsub_le_iff_right] using ha0) han hv
 convert hr using 1
 congr 2
 ring

lemma XV {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith only [hβ]
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hβ1,this]
 have hmem:(β:ℂ)∈closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith only [hβ1]:β-2<0)]
   linarith only [hβ]
 have hb:= (re_le_norm (JB β)).trans (Yw hmem)
 rw [VU hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith only [hβ1]:β-1<0)).mpr (by linarith only [hβ])
 linarith only [hb,hd]
end

lemma We {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]

lemma Jbl {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (JX χ ψ) s:= by
 rw [JX,←YL]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (We hs) (ZJ χ hs))
     (ZJ ψ hs)) (ZJ (JO χ ψ) hs)

lemma Jbm {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeries (JX χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s):= by
 have hz:= We hs
 have hχ:= ZJ χ hs
 have hψ:= ZJ ψ hs
 have hp:= ZJ (JO χ ψ) hs
 rw [JX,←YL,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,WE hs,
   Wf χ hs,Wf ψ hs,
   Wf (JO χ ψ) hs]
 ring

lemma VI {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith only [hq]
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith only []) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,ZH hχ hχ2 (by linarith only [hβ]),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (XV hβ hβ1).le
     (WW hχ hχ2 (by linarith only [hβ]) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply YX (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs=>Yj hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by linarith only [hpow]) (by linarith only [hβ]) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
   (fun s hs=>UB χ hs) hv
   (by simpa using ZH hχ hχ2 (x:=1) zero_lt_one)

lemma Jbk {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:JO χ ψ≠1)
   {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= Yj hp hs
 simp only [cast_mul] at hp'
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact Yj hχ hs
     · exact Yj hψ hs
   _≤_:= by nlinarith only [mul_nonneg hq0 hr0]

lemma Ub {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:JO ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖:= by
 let P:= fun s=>ψ.LFunction s*χ.LFunction s*(JO ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith only []) (by norm_num)
 have hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs=>Jbk hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using ZH hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using ZH hχ hχ2 (x:=1) zero_lt_one
 have hip:((JO ψ χ).LFunction 1).im=0:= by
   simpa using ZH hp (Jbv hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= YX (P:=P) (a:=JX ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by linarith only [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (JaM hψ2 hχ2)
   (by simp only [(YQ ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>Jbl ψ χ hs))
   (fun s hs=>Jbm ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this

lemma X6 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith only [hε1]
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith only [hε]
 by_cases hex:∃ r:ℕ, ∃ ψ:Ja (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith only [hβ1,hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= UW (by linarith only [hβ1,hβε]:0<ε/4)
     (by linarith only [hε1]:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith only [hβ1]) (by linarith only [hβ1])) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith only [hr]
   have hp:JO ψ χ≠1 :=
     Vd hψprim hχprim hχ2 hqr
   have hl:= Ub hχ hχ2 hψ hψ2 hp
     (by linarith only [hβ]) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (JO ψ χ) hp 1 (by simp only [one_re,tsub_le_iff_right,le_add_iff_nonneg_right]; linarith only [hβ1,hβε])
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; linarith only [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(JO ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith only [hβ1,hβε])
         dsimp [D]
         linarith only [hbase]
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have hlow:= hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):= rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_comm,mul_assoc] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith only [hβ₀1]) (by linarith only [hβ₀1]),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply VI hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith only [hε]) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩

lemma XR {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ,0<c∧∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi=>hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)

lemma UV (N:ℕ) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero=>exact ⟨1,zero_lt_one,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= XR
     ((univF:Finset (Ja (N+1))).filter (·≠1))
     (fun χ=>‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)

lemma Jcg {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= X6 hε hε1
 obtain ⟨d,hd,hdb⟩:= UV ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith only [hq,this]
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith only []) (by linarith only [hε])
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
section

lemma QC {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,D:= sum_le_sum (fun n _=>hb n)
       _=N*D:= by simp
       _≤q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

def Yg {q:ℕ} (χ:Ja q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)

lemma W3 {q:ℕ} [NeZero q] (χ:Ja q) :
   ‖Yg χ‖≤1:= by
 rw [Yg,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _≤∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _=>χ.norm_le_one _)
   _=q:= by simp

lemma JbC {q:ℕ} [NeZero q] {χ:Ja q} (hχ:χ≠1) :
   Yg χ=0:= by simp [Yg,VS hχ]

lemma Vy {q:ℕ} [NeZero q] (χ:Ja q)
   {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) (Yg χ) t‖≤2*q+3:= by
 let c:= Yg χ
 have hc:‖c‖≤1:= W3 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith only [hc,χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,Yg]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= QC (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n=>χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp only [zero_add,sum_sub_distrib,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero,sum_const,card_insert_of_notMem,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,Nat.cast_add,cast_one]
   ring
 have ht0:0≤t:= by linarith only [ht]
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith only [this]
 have heq:Je (JA (fun n=>χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [Je,Wj,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:= by
     gcongr
     · simpa only [cast_zero] using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _=_:= by ring

lemma W4 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s=JC (JA (fun n=>χ (n:ZMod q))) (Yg χ) s+
     Yg χ/(s-1):= by
 rw [ZY (J5 (fun n=>χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht=>Vy χ ht.le) hs,
   sub_add_cancel,Yv,←χ.LFunction_eq_LSeries hs]

lemma Yi {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Z3 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:JC (JA (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith only [hε1,hs]:0<s.re))] with z hz
   exact ZO hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 convert hb using 1
 congr 3
 ring

def ZE {q:ℕ} (χ:Ja q):ℂ → ℂ :=
 JC (JA (fun n=>χ (n:ZMod q))) (Yg χ)

lemma W2 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖ZE χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Yi hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith only [hp₀,hp₁]
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (Yg χ) (2*q+3) (ZW _)
     (J5 (fun n => χ.norm_le_one _)) (W3 χ)
     (by positivity) (fun t ht => Vy χ ht) s (by linarith only [he,hs])
   change ‖ZE χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₁]
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith only [he,hs])
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₀]

lemma YH {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp only [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
     ⟨hz,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
end

lemma Vj {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith only [hD]
 have hE0:0<E:= by linarith only [hE]
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith only [hp']
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith only [han]
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith only [hh,hu]

lemma JR {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith only [hδ]:(0:ℝ)≤1+δ)] at h
 linarith only [hδ1,hu,h,abs_nonneg t]

lemma J0 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖ZE χ s‖+1/‖s-1‖:= by
 rw [W4 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [ZE]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (W3 χ) (norm_nonneg _)

lemma Uz {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):ZE χ s=χ.LFunction s:= by
 rw [ZE,JbC hχ,ZO hχ hs]

lemma Ut {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith only [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= YH (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_absR]
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= hdiff
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hsmall.2 (by positivity)
       _ = _:= by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have htri:= norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):= by ring
     have hsi':= hsi hsmall.1
     rw [he] at hsi'
     linarith only [hdiff',htri,hsi']
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply Vj (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith only [hK,div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa only [ofReal_zero,mul_zero,add_zero] using JR hδ.le hδ1 (t := t) (u := 0) (by simp)
       have hreg:= hr (1:Ja q) (1+δ) (by simp; linarith only [hδ]) hn
       have hp:= J0 (1:Ja q)
         (s:=1+δ) (by simp; linarith only [hδ])
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:Ja q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       linarith only [hKP,hd]
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= YH (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith only [hδ]) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith only [hl,ht]
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= J0 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ])
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa only [ge_iff_le,sub_im,add_im,one_im,ofReal_im,add_zero,mul_im,mul_re,re_ofNat,I_re,mul_zero,im_ofNat,I_im,mul_one,sub_self,ofReal_re,zero_add,sub_zero,abs_mul,Nat.abs_ofNat] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           linarith only [ht']
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         have hP2:P≤P^2:= by nlinarith only [hP]
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         rw [Uz hχ2 (by rw [hrδ2]; linarith only [hδ])] at hreg
         have hP2:P≤P^2:= by nlinarith only [hP]
         exact hreg.trans (by nlinarith only [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo

lemma Q0 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= W2 (by linarith only [hε]:0<ε/16) (by linarith only [hε1]:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= Jcg (by linarith only [hε]:0<ε/8) (by linarith only [hε1]:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith only [hK]
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith only [hε]))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= Ut hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh

lemma VT {q:ℕ} [NeZero q] (χ:Ja q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith only [hKP]
 have hb (ψ:Ja q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= J0 ψ (s:=1+δ+I*u) (by simp; linarith only [hδ])
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa only [sub_re,add_re,one_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_sub_cancel_left] using re_le_norm ((1 : ℂ) + δ + I * u - 1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith only [hδ]) (JR hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   linarith only [hKP,hd]
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:Ja q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:= by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):= hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:= by convert hu using 1 <;> ring
 have hv:= le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:= by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv

lemma V7 {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hdif:= YH (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa only [pow_one] using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (VT χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)

lemma QE {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W2 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= Q0 (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= V7 hχ hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma Ug {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖JB s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv JB s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Z3 hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s (by linarith only [hε,hs])
 have hb₁:= h₁ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s hs
 change ‖JB s‖ ≤ _ at hb₀
 change ‖deriv JB s‖ ≤ _ at hb₁
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₁,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₀,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)

lemma Xs {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   deriv riemannZeta s=deriv JB s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z=>JB z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [VU hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (Yn hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv

lemma YN {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1≤z.re) (hw:1≤w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
   ⟨⟨hz,hzt⟩,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])

lemma W5 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖ZE ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= W2 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Ug hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith only [hK₀]
 have hK₁':0 < K₁:= by linarith only [hK₁]
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith only [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith only [hε,hs])).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [Xs (by linarith only [hs]) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith only [hK₁',hP,hnorm]
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)

lemma Ql {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖ZE ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith only [hK]
 have hP0:0 < P:= by linarith only [hP]
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply Vj (norm_nonneg _) hKP (by linarith only [hKP])
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using JR hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith only [hδ]) hn
     have hp:= J0 (1:Ja 1)
       (s:=1+δ) (by simp; linarith only [hδ])
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:Ja 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     linarith only [hKP,hd]
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= YN hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith only [hδ]) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith only [hl,hh]
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= J0 (1:Ja 1)
       (s:=1+δ+2*I*t) (by simp; linarith only [hδ])
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith only [hδ]) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith only [ht,hb]
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith only [hKP,hp,hreg,hfrac]
   have hprod:= (1:Ja 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring

lemma XW {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ t:ℝ,1≤|t| →
     c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0 < ε/14) (by linarith only [hε1]:ε/14 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤P:= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= Ql ht hK hP
   (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0≤|t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0≤|t|+2),div_eq_mul_inv] using hh

lemma U7 {t c K P δ:ℝ} (ht:1≤|t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= YN hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ≤K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _=_:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= VT (1:Ja 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _≤δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)

lemma Xr {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= XW (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= U7 ht hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma UG {s:ℂ} (hs:0<s.re) :
   deriv (Jd (1:Ja 1)) s=JB s+(s-1)*deriv JB s:= by
 have he:Jd (1:Ja 1) =ᶠ[𝓝 s] (fun z=>(z-1)*JB z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [Jd,ite_true] using Uq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (Yn hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv

lemma Xh {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (Jd (1:Ja 1)) s‖≤K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= Ug (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith only [hs])
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [UG (by linarith only [hε1,hs])]
 have hn:‖s-1‖≤‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _≤‖JB s‖+‖s-1‖*‖deriv JB s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _=_:= by ring

lemma XJ {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= Xr hε hε1
 let F:= Jd (1:Ja 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa only [add_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_im,mul_im,one_mul,zero_add,abs_le,Set.mem_Icc,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((WG 1).continuous.continuousAt).inv₀
     (YV 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith only [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,Jd,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
       LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith only [ht,hi]
   have hlow:= hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t| ≤ 1:= le_of_not_ge ht
   have hzS:z∈S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (YV 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     linarith only [hh]
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith only [ht1]) (by positivity) (by positivity)
     _ = 1/D:= by ring

def JW (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))

lemma Va {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
   (hw:w∈closedBall z r) :
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖≤r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4≤w.re:= by linarith only [hz,hr,hd,hre]
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp only [add_re,one_re,zero_re] at this
   linarith only [hwre,this]
 have hna:3/4≤‖w‖:= hwre.trans (re_le_norm w)
 have hnb:3/4≤‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith only [hwre,h]
 have ha:|z.im|≤‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith only [hd,ht,abs_im_le_norm z]
 have hb:|z.im|≤‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith only [hd,ht,hi]
 have ha':|z.im|+2≤4*‖w‖:= by linarith only [hr,hna,ha]
 have hb':|z.im|+2≤4*‖w+1‖:= by linarith only [hr,hnb,hb]
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0≤|z.im|+2) (by positivity:0≤4*‖w‖)
 linarith only [hp]

lemma JbT {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (JW f) (ball z r) ∧
     ∀ w∈closedBall z r,‖JW f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith only [hl,hMr,hd',ht]
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= Va hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= Va hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     linarith only [hden]
   simp only [JW,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring

lemma V8 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖≤M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (JW f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= JbT hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))

lemma Vs {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (JW f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith only [hP]
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= V8 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp

lemma VQ {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
   (hP:1≤P) (hd:0≤d) (hd1:d≤1/4) (hdη:d≤η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4≤w.re∧‖w‖+2≤3*(|t|+2):= by
 have hr:d/P^2≤d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖≤d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith only [hσ]:0≤σ)] at hnz
 constructor <;> linarith only [hσ,hdη,hr,hdist,hre,hσ2,hd1,hnorm,hnz,abs_nonneg t]

lemma Us (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0<ε:= by dsimp [ε]; positivity
 have hε1:ε≤1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= QE hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Yi (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0<K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0<d:= by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0<D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX hε.le
 have hlow:c*1/P≤‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith only [hre])
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:= by
     dsimp [X]
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _≤K₀*((q+2)*(‖w‖+2))^ε:= h
     _≤K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _=K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= Vs n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _=>(differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
open Real

def JE:ℝ → ℂ:= (Set.Ioc 0 1).indicator (fun t=>1-(t:ℂ))

lemma Z5 {s:ℂ} (hs:0<s.re) :
   HasMellin JE s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith only [hs]:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ=>(Set.Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
     (Set.Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=JE:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [JE,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh

lemma Uo {x:ℝ} (hx:0<x):JE x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_self,indicator_of_mem,sub_nonneg,sup_of_le_left,ofReal_sub,ofReal_one]
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_false,not_false_eq_true,indicator_of_notMem,max_eq_right (by linarith only [hx1] : 1 - x ≤ (0 : ℝ)),ofReal_zero]

lemma Ye {x:ℝ} (hx:0<x):ContinuousAt JE x:= by
 have he:JE =ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact Uo hy
 exact ((continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)).continuousAt).congr he.symm

lemma Xf {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith only [hs,h]
 have hai:|s.im|≤‖s‖:= abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:= one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 linarith only [hpi,hp]

lemma ZG {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= Xf (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb

lemma XG {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=JE x:= by
 have hσ0:(0:ℝ)<σ:= by linarith only [hσ]
 have hm (t:ℝ):mellin JE (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (Z5 (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin JE) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact ZG hσ
 rw [←mellinInv_mellin_eq σ JE hx (Z5 (by simpa using hσ0)).1 hF
   (Ye hx)]
 simp only [mellinInv,hm]

lemma Qx (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= XJ hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Xh hε hε1
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0 < X:= by linarith only [hX]
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (Jd (1:Ja 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= Vs n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (WG (1:Ja 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]

lemma Jay (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW (Jd χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= Us n
 obtain ⟨D₁,hD₁,h₁⟩:= Qx n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith only [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1≤((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [Jd,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)

lemma Yx {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (JW (Jd χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith only [hs,hh]
 exact (WF χ (YV χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open scoped FourierTransform

lemma Ud {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ]; exact ih.deriv

lemma Ja9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ=>f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))

lemma Q9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ=>f (z+a*t)) =
     fun t:ℝ=>a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero=>ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ=>z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((Ud (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

def ZM (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))

lemma Wo:Integrable ZM:= by
 change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))

lemma Wb {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t):Integrable g:= by
 exact (Wo.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma UP {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t) :
   ∫ t,‖g t‖≤M*(∫ t,ZM t):= by
 rw [←integral_const_mul]
 exact integral_mono (Wb hg hb).norm
   (Wo.const_mul M) hb

lemma JbA {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖≤M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:= by linarith only [Real.pi_gt_three]
 have hpow:|u|^n≤(2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 linarith only [hn',mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]

lemma JaF (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]

lemma Jad {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp only [mellinInv,one_div,mul_inv_rev,neg_add_rev,hn,LSeries.term_zero,zero_div,smul_eq_mul,mul_zero,integral_zero,smul_zero,↓reduceIte]
 rw [if_neg hn]
 have hi:= XG hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring

lemma YD {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring

lemma V1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ=>∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ=>‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [YD hy]
   exact (ZG hσ).norm.const_mul _
 refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
 simp_rw [YD hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _

lemma Q1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= V1 hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact Jad hσ hy a n

def YR (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))

lemma Jat {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*(1/x)))=YR a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),JE,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Set.Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h=>hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,JE,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>hm1 h.2),mul_zero]

lemma JaV {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=YR a x:= by
 rw [Q1 hσ (one_div_pos.mpr hx) a ha,Jat hx]

def Zs (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*JE y-JE y)

lemma Wc {s:ℂ} (hs:1<s.re) :
   HasMellin Zs s (1/((s-1)*s*(s+1))):= by
 have h₀:= Z5 (s:=s) (by linarith only [hs])
 have h₁:= Z5 (s:=s+(-1)) (by simp; linarith only [hs])
 have hshift:MellinConvergent (fun t:ℝ=>(t:ℂ)^(-1:ℂ)•JE t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul JE s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ)•(1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*JE t-JE t)) s _
 simpa only [smul_eq_mul] using hhalf

lemma V6 {y:ℝ} (hy:0<y) :
   ContinuousAt Zs y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Ye hy)
 apply ContinuousAt.mul _ (Ye hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')

lemma YE {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
   · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
 have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((ZG hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:= by simpa only [tsub_le_iff_right,sub_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,one_re] using re_le_norm ((σ : ℂ) + t * I - 1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith only [hσ]) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):= one_div_le_one_div_of_le (by linarith only [hσ]) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))

lemma JaC {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=Zs y:= by
 have hm (t:ℝ):mellin Zs (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (Wc (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin Zs) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact YE hσ
 rw [←mellinInv_mellin_eq σ Zs hy
   (Wc (by simpa using hσ)).1 hf (V6 hy)]
 simp only [mellinInv,hm]

lemma JaD {x:ℝ} (hx:1≤x) :
   Zs (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith only [hx]
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [Zs,Uo hy,max_eq_left (by linarith only [hy1]:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring

lemma Vr {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma Wt {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (Vr hy hf) (Vr hy hg),mul_add]

def Zb {q:ℕ} [NeZero q] (χ:Ja q)
   (σ t:ℝ):ℂ:= JW (Jd χ) (σ+2*π*t*I)

lemma Y9 {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (Zb χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 convert Ja9 h using 1
 ext t
 dsimp [Zb]
 congr 1
 ring

lemma Vt {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (Zb χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (JW (Jd χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 have he:Zb χ σ=(fun t:ℝ => JW (Jd χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [Zb]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (Q9 h n) t

lemma WP (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (Zb χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*ZM t:= by
 obtain ⟨D,hD,hb⟩:= Jay n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [Vt χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ZM t:= by
   dsimp [ZM]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith only [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*ZM t):= by gcongr
   _=_:= by ring

lemma YM {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (Zb χ σ)):= by
 obtain ⟨D,hD,hb⟩:= WP n
 exact Wb
   ((Y9 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)

lemma QG (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (JW (Jd χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= WP n
 let J:ℝ:= ∫ t,ZM t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hi:= YM χ hp hσ hσ2
 have hg:= Y9 χ hσ
 have hb':(∫ t,‖iteratedDeriv n (Zb χ σ) t‖)≤D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   UP (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= JbA hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (Zb χ σ) (realLog x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J≤|J|+1:= by linarith only [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _=_:= by ring

def J4 {q:ℕ} (χ:Ja q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)

def Zk {q:ℕ} (χ:Ja q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0

lemma QO {q:ℕ} (χ:Ja q):‖Zk χ‖≤1:= by
 unfold Zk
 split_ifs <;> norm_num

lemma Jbw {q:ℕ} (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (J4 χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

lemma Jav {q:ℕ} [NeZero q] (χ:Ja q) (n:ℕ) :
   ‖J4 χ n‖≤realLog n:= by
 rw [J4,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log

lemma Jau {q:ℕ} [NeZero q] (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeries (J4 χ) s/(s*(s+1))=
     JW (Jd χ) s+Zk χ*(1/((s-1)*s*(s+1))):= by
 have he:= V5 χ hs
 change Zm χ s=LSeries (J4 χ) s-_ at he
 have hlog:JW (Jd χ) s=Zm χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 rw [hlog,he,Zk]
 split_ifs <;> field_simp <;> ring

lemma Uu {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (JW (Jd χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (YM χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ=>Zb χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ=>JW (Jd χ) (σ+t*I)):= by
   ext t
   dsimp [Zb]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi

lemma X8 {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (JW (Jd χ)) (1/x)=
     YR (J4 χ) x-Zk χ*Zs (1/x):= by
 have he:YR (J4 χ) x=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*Zs (1/x):= by
   rw [←JaV hσ.le hx _ (Jbw χ (by simpa using hσ))]
   calc
     _=mellinInv σ (fun s=>JW (Jd χ) s+
         Zk χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [Jau χ (by simpa using hσ)]
     _=mellinInv σ (JW (Jd χ)) (1/x)+
         mellinInv σ (fun s=>Zk χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       Wt (one_div_pos.mpr hx)
         (Uu χ hp hσ.le hσ2) ((YE hσ).const_mul _)
     _=_:= by rw [JaF,JaC hσ (one_div_pos.mpr hx)]
 linear_combination -he

lemma Xi (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖YR (J4 χ) x-Zk χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= QG n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= X8 χ hp hσ hσ2 (by linarith only [hx]:0<x)
 rw [JaD hx.le] at he
 have he':YR (J4 χ) x-Zk χ*(x:ℂ)/2=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith only [hx]
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith only [hx])
   constructor <;> linarith only [ht0,ht1]
 exact (mul_le_mul (QO χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

def ZF (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n

lemma Xu {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   ZF a (x+h)-ZF a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊∪IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold ZF
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring

lemma Xt {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ)∧x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith only [hn',lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hx,hh])).mp h₂
   constructor <;> linarith only [hup,hlo]
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith only [hh,hx]:0≤x+h)
   linarith only [hlo,hup]
 calc
   _≤∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _≤∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _=((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul]
   _≤_:= mulRight_le hc (mul_nonneg hh hL)

lemma Ja0 {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖ZF a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖ZF a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= ZF a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= Xu (x:=x) hh.le a
   change ZF a (x+h)-ZF a x=_+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _=‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= Xt hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn

lemma UC (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   ZF a x=(x:ℂ)*YR a x:= by
 unfold ZF YR
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp

lemma X3 {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith only [hx]
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring

lemma XK (a:ℝ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤realLog x →
       ‖ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= Xi ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith only [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith only [this]
 have he:ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2=
     (x:ℂ)*(YR (J4 χ) x-Zk χ*(x:ℂ)/2):= by
   rw [UC _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _≤x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [X3 hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _≤_:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
     gcongr
open scoped Classical in

lemma Qy (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ,0<M∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= XK (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith only [hx]
 have hx1:1<x:= by linarith only [hx]
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith only [hA]
 have ha:0<a:= by dsimp [a]; linarith only [hA,hB]
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith only [hA])).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith only [hh1]
 have hy:1<x+h:= by linarith only [hhx,hh1]
 have hy2:x+h≤2*x:= by linarith only [hhx]
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _≤realLog (x^2):= log_le_log (by linarith only [hy]) (by nlinarith only [hx,hy2])
     _=_:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith only []
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith only [hq,hqpow,hLB]
 let E (y:ℝ):= ‖ZF (J4 χ) y-Zk χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _≤D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _≤D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖J4 χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hy]:0≤x+h)).mp (memIocF.mp hn).2
   exact (Jav χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:Jh x χ=
     (∑ n∈IocF 0 ⌊x⌋₊,J4 χ n)-Zk χ*(x:ℂ):= by
   classical
   simp only [Jh,Zf,J4,Zk]
   split_ifs <;> simp
 rw [heq]
 have hu:= Ja0 hx0.le hh0 (show 0≤2*L by positivity)
   (J4 χ) (Zk χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2 at hu
 have hδ:‖Zk χ‖*h/2≤h:= by
   have:= mulRight_le (QO χ) hh0.le
   linarith only [hyx,this]
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith only [hh1,hLy1,hLy2]
 have herr:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith only [hEx,hEy]
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _=15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _=L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _≤_:= mulRight_le hpower (by positivity)
       linarith only [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith only [])) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _=4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith only [])) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2:= hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _=_:= by ring

lemma Jb2:Jaq:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= Qy A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop,2≤x∧1≤realLog x∧(realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     YO (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith only [this],?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog

lemma bombieriVinogradov:Wr :=
 Wy Jb2
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction

namespace PrimeCluster

lemma Jcn {x:ℝ} (hx:2≤x) {q c:ℕ} (hc:c<q)
   (hcop:c.Coprime q) :
   |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c),realLog p) -
       x/q.totient|≤(Jr x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n=>n%q=c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c)
 have hP:s.filter Nat.Prime=P:= by
   ext n
   simp only [s,P,mem_filter,mem_Ioc,mem_range]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have hsum:∑ n∈s.filter Nat.Prime,mangoldt n =
     ∑ p∈P,realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n∈s.filter (fun n=>¬ n.Prime),mangoldt n
 have hD:D≤2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith only [hx]))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
     (fun n _ _=>vonMangoldt_nonneg)
 have hD0:0≤D:= sum_nonneg fun n _=>vonMangoldt_nonneg
 have hsplit:(∑ p∈P,realLog p)+D =
     Zd mangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|Zd mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (Jr x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r=>if Nat.Coprime r q then
     NNReal.mk |Zd mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop,NNReal.coe_mk,Jr] using NNReal.coe_le_coe.mpr h
 change |(∑ p∈P,realLog p)-x/q.totient|≤_
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1,hsup.2,hsplit,hD,hD0]
end PrimeCluster

namespace PrimeCluster

lemma Jb9 {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
   ∃ C:ℝ,0≤C∧∀ x:ℝ,2≤x → x≤X → ∀ a:ℕ→ℕ,
     (∑ q∈Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/(totient q:ℝ)|)≤C*x/(log x)^A:= by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:= by linarith only [hX]
 have l2:0<log 2:= log_pos (by norm_num)
 have lX:0<log X:= log_pos (by linarith only [hX])
 have T0:0≤T:= by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0<x:= by linarith only [hx]
 have lx:0<log x:= log_pos (by linarith only [hx])
 have lp:= rpow_pos_of_pos lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= floor_mono (div_le_div₀ (sqrt_nonneg _)
   (sqrt_le_sqrt hxX) (rpow_pos_of_pos l2 B)
   (rpow_le_rpow l2.le (log_le_log (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)).card≤⌊X⌋₊+1 :=
   (card_filter_le _ _).trans (by simpa only [card_range,add_le_add_iff_right] using add_le_add_rightN (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
       log p-x/(totient q:ℝ)|≤T:= by
   let S:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)
   have su:(∑ p∈S,log p)≤((⌊X⌋₊:ℝ)+1)*X:= by
     calc _≤∑ p∈S,X:= by
            apply sum_le_sum; intro p hp
            have pp:= (mem_filter.mp hp).2.1
            have pn:= mem_range.mp (mem_filter.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (floor_le xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _≤_:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p∈S,log p:= sum_nonneg (fun p hp =>
     log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast totient_pos.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p∈S,log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [abs_le]
   constructor <;> linarith only [hxX,sl,dv,xp,su,div_nonneg xp.le (by positivity:(0:ℝ)≤totient q),
     mul_nonneg (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q∈Icc 1 Q,|∑ p∈(range (⌊x⌋₊+1)).filter
     (fun p=>p.Prime∧p%q=a q%q),log p-x/(totient q:ℝ)|)≤K*T:= by
   calc _≤∑ _q∈Icc 1 Q,T:= sum_le_sum each
        _≤_:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _≤K*T*(log X)^A:= mul_le_mul est (rpow_le_rpow lx.le (log_le_log xp hxX) hA.le) lp.le (by positivity)
      _≤_:= le_mul_of_one_le_right (by positivity) (by linarith only [hx])
end PrimeCluster

namespace PrimeCluster

lemma primeBV (hbv:Wr) :
   ∀ A:ℝ,0<A → ∃ B C:ℝ,∀ x:ℝ,2≤x → ∀ a:ℕ → ℕ,
     (∀ q,(a q).Coprime q) →
     (∑ q∈Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/q.totient|)≤C*x/(log x)^A:= by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:= hbv A hA
 let B:= max b (A+1)
 let T:= max (max X (exp 1)) 3
 have hT:3≤T:= le_max_right _ _
 obtain ⟨D,hD,small⟩:= Jb9 hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have hx0:0<x:= by linarith only [hx]
 have hl:0<log x:= log_pos (by linarith only [hx])
 by_cases hxT:x≤T
 · exact (small x hx hxT a).trans (by gcongr; exact le_max_left _ _)
 have hXT:X≤T:= (le_max_left _ _).trans (le_max_left _ _)
 have heT:exp 1≤T:= (le_max_right _ _).trans (le_max_left _ _)
 have hl1:1≤log x:= (le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:= ⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ)≤√x/log x^B:= floor_le (by positivity)
 have hB:log x^b≤log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
 have hBA:log x^(A+1)≤log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_right _ _)
 have hQ:Q≤⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow,rpow_neg hl.le,← div_eq_mul_inv]
   exact floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB)
 have herr:= h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at herr=>rw [rpow_neg hl.le,← div_eq_mul_inv]
 have hmain:(∑ q∈Icc 1 Q,(Jr x q:ℝ))≤M*x/log x^A:= by
   refine le_trans ?_ herr
   exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _=>NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x)≤√x:= by
   have hq:= (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
   rw [rpow_add hl,rpow_one] at hBA
   exact (mulLeft_le hBA (cast_nonneg _)).trans hq
 have hprimepow:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:= by
   apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
   linarith only [mulRight_le hQ' (sqrt_nonneg x),sq_sqrt hx0.le]
 calc
   _≤∑ q∈Icc 1 Q,((Jr x q:ℝ)+2*√x*log x):= by
     apply sum_le_sum
     intro q hq
     exact Jcn hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _=(∑ q∈Icc 1 Q,(Jr x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _≤M*x/log x^A+2*x/log x^A:= add_le_add hmain hprimepow
   _≤_:= by rw [← add_div,← add_mul]; gcongr; exact le_max_right _ _
end PrimeCluster

namespace M511

lemma res {d : ℕ} (hd : Odd d) (p : ℕ) :
    p % d = (if Odd d then d - 2 else 1) % d ↔ d ∣ p + 2 := by
  rw [if_pos hd]
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 1 := by have := hd.pos; omega
    subst this
    simp [Nat.mod_one]
  · constructor
    · intro e
      have h2 : Nat.ModEq d (p + 2) (d - 2 + 2) := Nat.ModEq.add_right 2 e
      rw [Nat.sub_add_cancel h] at h2
      exact (Nat.modEq_zero_iff_dvd).1 (h2.trans (by simp [Nat.ModEq]))
    · intro e
      refine Nat.ModEq.add_right_cancel' 2 ?_
      rw [Nat.sub_add_cancel h]
      exact ((Nat.modEq_zero_iff_dvd).2 e).trans (by simp [Nat.ModEq])
end M511
end

namespace TwinUpper
open Finset Filter Asymptotics
open scoped BigOperators Topology

noncomputable def weightW (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
end TwinUpper
end

section
namespace HLTypeIbTail
open Finset Filter Real ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

private noncomputable def psiNat (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Λ n

private noncomputable def psiErr (N : ℕ) : ℝ :=
  psiNat N - (N : ℝ)

private noncomputable def Lsum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, Λ m / (m : ℝ)

noncomputable def harm (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)

noncomputable def gSum (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ)

private lemma psi_sub_x_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |psiErr N| ≤ C * (N:ℝ) / (Real.log (N:ℝ)) ^ 5 := by
  obtain ⟨C,hC,Y,_,h⟩ := OAI.LargePrimeGaps.Jb2 5 1 (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Y),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hl
  have hc : ∀ a : ℕ, (1:Ja 1) (a:ZMod 1) = 1 := fun a =>
    MulChar.one_apply ((ZMod.isUnit_iff_coprime a 1).mpr (Nat.coprime_one_right _))
  have hp := h n hn 1 (by decide) (by simpa using hl) (1:Ja 1)
    DirichletCharacter.isPrimitive_one_level_one
  have he : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext k;rw [Finset.mem_Ioc,Finset.mem_Icc];omega
  rw [OAI.LargePrimeGaps.Jh,OAI.LargePrimeGaps.Zf,Nat.floor_natCast,he,if_pos rfl] at hp
  simp only [hc,one_mul,←Complex.ofReal_sum,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hp
  rw [Real.rpow_neg (Real.log_natCast_nonneg n),show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hp
  simpa only [psiErr,psiNat,div_eq_mul_inv] using hp

private lemma psi_sub_x_all :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |psiErr N| ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  obtain ⟨C0, hC0, hev⟩ := psi_sub_x_eventually
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  let B : ℝ := ∑ n ∈ Finset.Icc 2 (N0 + 2),
    |psiErr n| * (Real.log (n : ℝ)) ^ 5 / (n : ℝ)
  refine ⟨C0 + B + 1, by
    have hB : 0 ≤ B := Finset.sum_nonneg fun n hn => by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      positivity
    linarith, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hbig : N0 ≤ N
  · have hB : 0 ≤ B := Finset.sum_nonneg fun n hn => by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      positivity
    refine (hN0 N hbig).trans ?_
    gcongr
    linarith
  · have hmem : N ∈ Finset.Icc 2 (N0 + 2) := Finset.mem_Icc.mpr ⟨hN, by omega⟩
    have hle : |psiErr N| * (Real.log (N : ℝ)) ^ 5 / (N : ℝ) ≤ B :=
      Finset.single_le_sum (f := fun n => |psiErr n| * (Real.log (n : ℝ)) ^ 5 / (n : ℝ))
        (fun n hn => by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
          positivity) hmem
    have hB1 : |psiErr N| * (Real.log (N : ℝ)) ^ 5 / (N : ℝ) ≤ C0 + B + 1 := by linarith
    have hB2 : |psiErr N| * (Real.log (N : ℝ)) ^ 5 ≤ (C0 + B + 1) * (N : ℝ) := by
      rwa [div_le_iff₀ hNpos] at hB1
    rwa [le_div_iff₀ (by positivity)]

lemma log_succ_sub_log_bounds (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ∧
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
    rw [Real.log_div hmpos.ne' hm1pos.ne'] at h
    have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm1pos.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
    rw [Real.log_div hm1pos.ne' hmpos.ne'] at h
    have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      push_cast; field_simp [hmpos.ne']; ring
    linarith

private lemma inv_mul_log_pow5_le_sub (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) ≤
      1 / (4 * (Real.log (m : ℝ)) ^ 4) - 1 / (4 * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 4) := by
  set a := Real.log (m : ℝ)
  set b := Real.log ((m + 1 : ℕ) : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have ha : 0 < a := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hab : a ≤ b := Real.log_le_log hmpos (by push_cast; linarith)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : 1 ≤ ((m + 1 : ℕ) : ℝ) * (b - a) := by
    have h1 := (log_succ_sub_log_bounds m (by omega)).1
    rwa [div_le_iff₀ hm1pos, mul_comm] at h1
  have hpoly : 4 * a ^ 3 ≤ b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
    have h1 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha.le hab 3
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    nlinarith [mul_le_mul_of_nonneg_right h2 ha.le, mul_le_mul_of_nonneg_right hab (sq_nonneg a)]
  have hmul1 : 4 * a ^ 3 ≤ ((m + 1 : ℕ) : ℝ) * (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by
    calc 4 * a ^ 3 = 1 * (4 * a ^ 3) := (one_mul _).symm
      _ ≤ (((m + 1 : ℕ) : ℝ) * (b - a)) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) :=
          mul_le_mul hba hpoly (by positivity) (by linarith)
  have hmul2 : 4 * a ^ 4 ≤ ((m + 1 : ℕ) : ℝ) * (b ^ 4 - a ^ 4) * b := by
    have hfac : ((m + 1 : ℕ) : ℝ) * (b ^ 4 - a ^ 4) * b =
        (((m + 1 : ℕ) : ℝ) * (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) * b := by ring
    rw [hfac]
    calc 4 * a ^ 4 = (4 * a ^ 3) * a := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) * (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) * b :=
          mul_le_mul hmul1 hab ha.le (by positivity)
  have hrhs : 1 / (4 * a ^ 4) - 1 / (4 * b ^ 4) = (b ^ 4 - a ^ 4) / (4 * a ^ 4 * b ^ 4) := by
    field_simp [ha.ne', hb.ne']
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (4 * a ^ 4 * b ^ 4) = (4 * a ^ 4) * b ^ 4 := by ring
    _ ≤ (((m + 1 : ℕ) : ℝ) * (b ^ 4 - a ^ 4) * b) * b ^ 4 :=
        mul_le_mul_of_nonneg_right hmul2 (by positivity)
    _ = (b ^ 4 - a ^ 4) * (((m + 1 : ℕ) : ℝ) * b ^ 5) := by ring

private lemma sum_inv_mul_log_pow5_Ico_le (N M : ℕ) (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∑ m ∈ Finset.Ico N M,
      (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) ≤
      1 / (4 * (Real.log (N : ℝ)) ^ 4) := by
  let F : ℕ → ℝ := fun k => 1 / (4 * (Real.log (k : ℝ)) ^ 4)
  have hle : ∑ m ∈ Finset.Ico N M,
      (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) ≤
      ∑ m ∈ Finset.Ico N M, (F m - F (m + 1)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    exact inv_mul_log_pow5_le_sub m (hN.trans (Finset.mem_Ico.mp hm).1)
  have htel : ∀ k : ℕ, N ≤ k → ∑ m ∈ Finset.Ico N k, (F m - F (m + 1)) = F N - F k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      ring
  refine hle.trans ?_
  rw [htel M hNM]
  have hFM : 0 ≤ F M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hN.trans hNM)
    have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
    positivity
  linarith

lemma harm_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    harm N ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harm]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    unfold harm at ih ⊢
    rw [hsplit, Finset.sum_insert hnot]
    have hlog := (log_succ_sub_log_bounds k hk).1
    linarith

lemma harm_sub_log_asymp :
    ∃ γ₀ : ℝ, ∀ N : ℕ, 1 ≤ N → |harm N - Real.log (N : ℝ) - γ₀| ≤ (1 : ℝ) / (N : ℝ) := by
  let a : ℕ → ℝ := fun m => if m = 0 then 0 else
    1 / (m : ℝ) - (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
  have ha_nn : ∀ m, 0 ≤ a m := by
    intro m
    by_cases hm : m = 0
    · simp [a, hm]
    · simp only [a, hm, ↓reduceIte]
      linarith [(log_succ_sub_log_bounds m (by omega)).2]
  have ha_le : ∀ m, 1 ≤ m → a m ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    simp only [a, show m ≠ 0 by omega, ↓reduceIte]
    linarith [(log_succ_sub_log_bounds m hm).1]
  have hsum_Ico : ∀ N M : ℕ, 1 ≤ N → N ≤ M →
      ∑ m ∈ Finset.Ico N M, a m ≤ (1 : ℝ) / (N : ℝ) := by
    intro N M hN hNM
    have hle : ∑ m ∈ Finset.Ico N M, a m ≤
        ∑ m ∈ Finset.Ico N M, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun m hm => ha_le m (hN.trans (Finset.mem_Ico.mp hm).1)
    have htel : ∀ k, N ≤ k →
        ∑ m ∈ Finset.Ico N k, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
    refine hle.trans ?_
    rw [htel M hNM]
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hsum_a : Summable a := by
    refine summable_of_sum_range_le ha_nn (c := 1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsplit : ∑ m ∈ Finset.range n, a m = a 0 + ∑ m ∈ Finset.Ico 1 n, a m := by
        rw [← Finset.sum_range_add_sum_Ico a (by omega : 1 ≤ n), Finset.sum_range_one]
      rw [hsplit]
      have ha0 : a 0 = 0 := by simp [a]
      rw [ha0, zero_add]
      simpa using hsum_Ico 1 n le_rfl hn
  refine ⟨∑' m, a m, fun N hN => ?_⟩
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      harm k - Real.log (k : ℝ) =
        ∑ m ∈ Finset.range k, a m + (1 / (k : ℝ) - (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [harm, a]
    | succ k hk ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hharm : harm (k + 1) = harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
        unfold harm; rw [hsplit, Finset.sum_insert hnot]; ring
      rw [hharm, Finset.sum_range_succ]
      simp only [a, show k ≠ 0 by omega, ↓reduceIte] at ih ⊢
      linarith
  have hhd := hdiff N hN
  have htail : (∑' m, a m) - ∑ m ∈ Finset.range N, a m = ∑' m, a (m + N) := by
    rw [← hsum_a.sum_add_tsum_nat_add N]
    ring
  have htail_nn : 0 ≤ ∑' m, a (m + N) := tsum_nonneg fun m => ha_nn (m + N)
  have htail_le : ∑' m, a (m + N) ≤ 1 / (N : ℝ) := by
    refine Real.tsum_le_of_sum_range_le (fun m => ha_nn (m + N)) fun k => ?_
    have heq : ∑ m ∈ Finset.range k, a (m + N) = ∑ m ∈ Finset.Ico N (N + k), a m := by
      refine Finset.sum_nbij (fun m => m + N) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; dsimp only at h; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨y - N, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel hy.1⟩
      · intro m _; rfl
    rw [heq]
    exact hsum_Ico N (N + k) hN (by omega)
  have hterm : harm N - Real.log (N : ℝ) - ∑' m, a m =
      1 / (N : ℝ) - ∑' m, a (m + N) := by
    linarith [hhd, htail]
  rw [hterm, abs_le]
  constructor <;> linarith

private lemma Lsum_eq_abel (N : ℕ) (hN : 1 ≤ N) :
    Lsum N = harm N + psiErr N / (N : ℝ) +
      ∑ m ∈ Finset.Ico 1 N, psiErr m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Lsum, harm, psiErr, psiNat, ArithmeticFunction.vonMangoldt_apply_one]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hL : Lsum (k + 1) = Lsum k + Λ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      unfold Lsum; rw [hsplit, Finset.sum_insert hnot]; ring
    have hH : harm (k + 1) = harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
      unfold harm; rw [hsplit, Finset.sum_insert hnot]; ring
    have hpsi : psiNat (k + 1) = psiNat k + Λ (k + 1) := by
      unfold psiNat; rw [hsplit, Finset.sum_insert hnot]; ring
    have hLam : Λ (k + 1) = 1 + psiErr (k + 1) - psiErr k := by
      unfold psiErr; rw [hpsi]; push_cast; ring
    rw [hL, ih, hH, Finset.sum_Ico_succ_top hk, hLam]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hk1 ⊢
    field_simp [hk0, hk1]
    ring

private lemma Lsum_asymp :
    ∃ (cL C1 : ℝ), 0 < C1 ∧ ∀ N : ℕ, 2 ≤ N →
      |Lsum N - (Real.log (N : ℝ) + cL)| ≤ C1 / (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨C0, hC0, hpsi⟩ := psi_sub_x_all
  obtain ⟨γ₀, hγ⟩ := harm_sub_log_asymp
  let f : ℕ → ℝ := fun m => if m = 0 then 0 else psiErr m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
  have hf_bd : ∀ m : ℕ, 2 ≤ m →
      |f m| ≤ C0 * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5)) * 32 := by
    intro m hm
    simp only [f, show m ≠ 0 by omega, ↓reduceIte]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hlog_ratio : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      have hsq : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; nlinarith
      calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log hm1pos hsq
        _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
    have hpow5 : (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 ≤ 32 * (Real.log (m : ℝ)) ^ 5 := by
      calc (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5 ≤ (2 * Real.log (m : ℝ)) ^ 5 :=
            pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))) hlog_ratio 5
        _ = 32 * (Real.log (m : ℝ)) ^ 5 := by ring
    rw [abs_div, abs_of_pos (mul_pos hmpos hm1pos)]
    calc |psiErr m| / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
        ≤ (C0 * (m : ℝ) / (Real.log (m : ℝ)) ^ 5) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (hpsi m hm) (by positivity)
      _ = C0 / (((m + 1 : ℕ) : ℝ) * (Real.log (m : ℝ)) ^ 5) := by
          field_simp [hmpos.ne', hm1pos.ne', hlogm.ne']
      _ ≤ C0 * (1 / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5)) * 32 := by
          have hlog1 : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))
          rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hpow5 (mul_nonneg hC0.le hm1pos.le)]
  have hsum_Ico_abs : ∀ N M : ℕ, 2 ≤ N → N ≤ M →
      ∑ m ∈ Finset.Ico N M, |f m| ≤ 8 * C0 / (Real.log (N : ℝ)) ^ 4 := by
    intro N M hN hNM
    calc ∑ m ∈ Finset.Ico N M, |f m|
        ≤ ∑ m ∈ Finset.Ico N M,
            (32 * C0) * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have := hf_bd m (hN.trans (Finset.mem_Ico.mp hm).1)
          linarith
      _ = (32 * C0) * ∑ m ∈ Finset.Ico N M,
            (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ)) ^ 5) := by
          rw [← Finset.mul_sum]
      _ ≤ (32 * C0) * (1 / (4 * (Real.log (N : ℝ)) ^ 4)) := by
          exact mul_le_mul_of_nonneg_left (sum_inv_mul_log_pow5_Ico_le N M hN hNM) (by positivity)
      _ = 8 * C0 / (Real.log (N : ℝ)) ^ 4 := by ring
  have hsum_abs : Summable (fun m => |f m|) := by
    refine summable_of_sum_range_le (fun m => abs_nonneg _)
      (c := |f 1| + 8 * C0 / (Real.log 2) ^ 4) fun n => ?_
    by_cases hn2 : n ≤ 2
    · have hsub : Finset.range n ⊆ {0, 1} := by
        intro x hx; simp only [Finset.mem_range] at hx; simp; omega
      calc ∑ m ∈ Finset.range n, |f m|
          ≤ ∑ m ∈ ({0, 1} : Finset ℕ), |f m| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        _ = |f 1| := by simp [f]
        _ ≤ |f 1| + 8 * C0 / (Real.log 2) ^ 4 := by
            have : 0 ≤ 8 * C0 / (Real.log 2) ^ 4 := by
              have : 0 < Real.log 2 := Real.log_pos (by norm_num)
              positivity
            linarith
    · have h2n : 2 ≤ n := by omega
      have hsplit : ∑ m ∈ Finset.range n, |f m| =
          (∑ m ∈ Finset.range 2, |f m|) + ∑ m ∈ Finset.Ico 2 n, |f m| :=
        (Finset.sum_range_add_sum_Ico (fun m => |f m|) h2n).symm
      rw [hsplit]
      have hr2 : ∑ m ∈ Finset.range 2, |f m| = |f 1| := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [f]
      rw [hr2]
      have htail := hsum_Ico_abs 2 n le_rfl h2n
      norm_num at htail ⊢
      linarith
  have hsum_f : Summable f := hsum_abs.of_abs
  refine ⟨γ₀ + ∑' m, f m, 24 + 10 * C0, by positivity, fun N hN => ?_⟩
  have hL := Lsum_eq_abel N (by omega)
  have hsum_eq : ∑ m ∈ Finset.Ico 1 N, psiErr m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) =
      ∑ m ∈ Finset.range N, f m := by
    have hsplit : ∑ m ∈ Finset.range N, f m = f 0 + ∑ m ∈ Finset.Ico 1 N, f m := by
      rw [← Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ N), Finset.sum_range_one]
    rw [hsplit, show f 0 = 0 by simp [f], zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
    simp [f, hm1]
  rw [hsum_eq] at hL
  have htail_eq : (∑' m, f m) - ∑ m ∈ Finset.range N, f m = ∑' m, f (m + N) := by
    rw [← hsum_f.sum_add_tsum_nat_add N]; ring
  have htail_bd : |∑' m, f (m + N)| ≤ 8 * C0 / (Real.log (N : ℝ)) ^ 4 := by
    have h1 : |∑' m, f (m + N)| ≤ ∑' m, |f (m + N)| := by
      have hs : Summable (fun m => |f (m + N)|) := hsum_abs.comp_injective (add_left_injective N)
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun m => f (m + N)) hs
    refine h1.trans ?_
    refine Real.tsum_le_of_sum_range_le (fun m => abs_nonneg _) fun k => ?_
    have heq : ∑ m ∈ Finset.range k, |f (m + N)| = ∑ m ∈ Finset.Ico N (N + k), |f m| := by
      refine Finset.sum_nbij (fun m => m + N) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; dsimp only at h; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨y - N, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel hy.1⟩
      · intro m _; rfl
    rw [heq]
    exact hsum_Ico_abs N (N + k) hN (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 24 / (Real.log (N : ℝ)) ^ 4 := by
    have hexp := Real.pow_div_factorial_le_exp (Real.log (N : ℝ)) hlog_pos.le 4
    rw [Real.exp_log hNpos] at hexp
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hexp
    rw [div_le_div_iff₀ hNpos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 24)]
  have herr_bd : |psiErr N / (N : ℝ)| ≤ 2 * C0 / (Real.log (N : ℝ)) ^ 4 := by
    rw [abs_div, abs_of_pos hNpos]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have := Real.log_le_log (by norm_num) h2
      linarith [Real.log_two_gt_d9]
    calc |psiErr N| / (N : ℝ)
        ≤ (C0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5) / (N : ℝ) :=
          div_le_div_of_nonneg_right (hpsi N hN) hNpos.le
      _ = C0 / (Real.log (N : ℝ)) ^ 5 := by field_simp [hNpos.ne']
      _ ≤ 2 * C0 / (Real.log (N : ℝ)) ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ) := by ring
          rw [hpow]
          have hC0log : 0 ≤ C0 * (Real.log (N : ℝ)) ^ 4 :=
            mul_nonneg hC0.le (pow_nonneg hlog_pos.le 4)
          nlinarith [mul_le_mul_of_nonneg_left hlog2 hC0log]
  have hdecomp : Lsum N - (Real.log (N : ℝ) + (γ₀ + ∑' m, f m)) =
      (harm N - Real.log (N : ℝ) - γ₀) + psiErr N / (N : ℝ) - ∑' m, f (m + N) := by
    linarith [hL, htail_eq]
  rw [hdecomp]
  have h1 : |harm N - Real.log (N : ℝ) - γ₀| ≤ 24 / (Real.log (N : ℝ)) ^ 4 :=
    (hγ N (by omega)).trans hinv_le
  calc |(harm N - Real.log (N : ℝ) - γ₀) + psiErr N / (N : ℝ) - ∑' m, f (m + N)|
      ≤ |(harm N - Real.log (N : ℝ) - γ₀) + psiErr N / (N : ℝ)| + |∑' m, f (m + N)| :=
        abs_sub _ _
    _ ≤ |harm N - Real.log (N : ℝ) - γ₀| + |psiErr N / (N : ℝ)| + |∑' m, f (m + N)| := by
        linarith [abs_add_le (harm N - Real.log (N : ℝ) - γ₀) (psiErr N / (N : ℝ))]
    _ ≤ 24 / (Real.log (N : ℝ)) ^ 4 + 2 * C0 / (Real.log (N : ℝ)) ^ 4 +
          8 * C0 / (Real.log (N : ℝ)) ^ 4 := by linarith
    _ = (24 + 10 * C0) / (Real.log (N : ℝ)) ^ 4 := by ring

private lemma moebius_mul_log_eq (n : ℕ) :
    (μ n : ℝ) * Real.log (n : ℝ) =
      -(∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Λ x.2) := by
  let f : ArithmeticFunction ℝ := ⟨fun k => (μ k : ℝ) * Real.log (k : ℝ), by simp⟩
  have hf_mul_zeta : f * (ζ : ArithmeticFunction ℝ) = -Λ := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    have hconv1 : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k =
        (1 : ArithmeticFunction ℝ) k := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
    have hlog_zero : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k * Real.log (k : ℝ) = 0 := by
      rw [hconv1]
      by_cases hk1 : k = 1
      · simp [hk1]
      · simp [ArithmeticFunction.one_apply_ne hk1]
    have hsum_split :
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (k : ℝ) =
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.1 : ℝ) +
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.2 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; rw [h, zero_mul] at hprod; exact hne hprod.symm)
      have h2 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm)
      have hkcast : (k : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
      rw [hkcast, Real.log_mul h1 h2]
      ring
    have hmu_log : ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.2 : ℝ) = Λ k := by
      have h1 : ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) k = Λ k := by
        rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
      rw [ArithmeticFunction.mul_apply] at h1
      simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply] using h1
    have hLHS : ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (k : ℝ) = 0 := by
      have : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k =
          ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) := by
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
          ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm
        simp [hx2]
      rw [← Finset.sum_mul, ← this]
      exact hlog_zero
    have hf_apply : (f * (ζ : ArithmeticFunction ℝ)) k =
        ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log (x.1 : ℝ) := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by intro h; rw [h, mul_zero] at hprod; exact hne hprod.symm
      simp [f, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
    rw [ArithmeticFunction.neg_apply, hf_apply]
    linarith
  have hmain : f = -((μ : ArithmeticFunction ℝ) * Λ) := by
    calc f = f * 1 := (mul_one f).symm
      _ = f * ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) := by
          rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
      _ = (f * (ζ : ArithmeticFunction ℝ)) * (μ : ArithmeticFunction ℝ) := (mul_assoc _ _ _).symm
      _ = (-Λ) * (μ : ArithmeticFunction ℝ) := by rw [hf_mul_zeta]
      _ = -((μ : ArithmeticFunction ℝ) * Λ) := by
          ext k
          simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.neg_apply, neg_mul,
            Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_nbij (fun x => (x.2, x.1)) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Nat.mem_divisorsAntidiagonal] at hx ⊢
            exact ⟨by rw [mul_comm]; exact hx.1, hx.2⟩
          · intro x₁ _ x₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro y hy
            simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hy
            exact ⟨(y.2, y.1), by simp [Nat.mem_divisorsAntidiagonal, mul_comm, hy.1, hy.2], rfl⟩
          · intro x _; ring
  have hval := congrArg (fun g : ArithmeticFunction ℝ => g n) hmain
  simpa [f, ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply] using hval

lemma abs_gSum_le_two (N : ℕ) : |gSum N| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [gSum]
  have h1 : (1 : ℝ) = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) := by
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ n ∈ Finset.Icc 2 N, ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hn1 : n ≠ 1 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hconv : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n = 0 := by
        rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn1]
      rw [← hconv, ArithmeticFunction.mul_apply]
      rw [Nat.sum_divisorsAntidiagonal (fun d e => ((μ : ArithmeticFunction ℝ) d) * ((ζ : ArithmeticFunction ℝ) e))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos : n / d ≠ 0 := by
        have hle := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd)
        have hd0 := Nat.pos_of_mem_divisors hd
        exact Nat.div_ne_zero_iff.mpr ⟨hd0.ne', hle⟩
      simp [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, hdpos]
    simp [hrest]
  have hinter : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
    have hLHS : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) =
        ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => n.divisors), (μ p.2 : ℝ) := by
      rw [Finset.sum_sigma']
    have hRHS : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) =
        ∑ q ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)), (μ q.1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      ring
    rw [hLHS, hRHS]
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hp1, hpN⟩, hdvd, _⟩ := hp
      have hd0 : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
      refine ⟨⟨hd0, hdle.trans hpN⟩, ⟨Nat.div_pos hdle hd0, Nat.div_le_div_right hpN⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd heq
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.1 / p₁.2 * p₁.2 := (Nat.div_mul_cancel hp₁.2.1).symm
          _ = p₂.1 / p₂.2 * p₂.2 := by rw [hq, h2]
          _ = p₂.1 := Nat.div_mul_cancel hp₂.2.1
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hle : q.1 * q.2 ≤ N := by
          calc q.1 * q.2 ≤ q.1 * (N / q.1) := Nat.mul_le_mul_left _ hq.2.2
            _ ≤ N := Nat.mul_div_le N q.1
        refine ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hle⟩, dvd_mul_right _ _, (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hq.1.1))
    · intro p _; rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiff : |(N : ℝ) * gSum N - 1| ≤ (N : ℝ) := by
    rw [h1, hinter]
    unfold gSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 N, ((N : ℝ) * ((μ d : ℝ) / (d : ℝ)) - (μ d : ℝ) * ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 N, |(N : ℝ) * ((μ d : ℝ) / (d : ℝ)) - (μ d : ℝ) * ((N / d : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hfac : (N : ℝ) * ((μ d : ℝ) / (d : ℝ)) - (μ d : ℝ) * ((N / d : ℕ) : ℝ) =
              (μ d : ℝ) * ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)) := by ring
          rw [hfac, abs_mul]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          have hfrac : |(N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)| ≤ 1 := by
            have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hdpos]
              exact_mod_cast Nat.div_mul_le_self N d
            have hlt : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
              rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
              have hnat : N ≤ (1 + N / d) * d := by
                have h := Nat.div_add_mod N d
                have hm := Nat.mod_lt N (Finset.mem_Icc.mp hd).1
                nlinarith
              exact_mod_cast hnat
            rw [abs_of_nonneg (by linarith)]
            exact hlt
          nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ))]
      _ = (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hmul : (N : ℝ) * |gSum N| ≤ 2 * (N : ℝ) := by
    have htri := abs_add_le ((N : ℝ) * gSum N - 1) 1
    simp only [sub_add_cancel, abs_one] at htri
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (N : ℝ) * |gSum N| = |(N : ℝ)| * |gSum N| := by rw [abs_of_pos hNpos]
      _ = |(N : ℝ) * gSum N| := (abs_mul _ _).symm
      _ ≤ 2 * (N : ℝ) := by linarith
  nlinarith

private lemma sum_moebius_log_div_hyperbola (N Y : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      -(∑ d ∈ Finset.Icc 1 (N / Y), (μ d : ℝ) / (d : ℝ) * Lsum (N / d)) -
      ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum (N / Y)) := by
  let X := N / Y
  have hLHS : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      -(∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
          ((μ x.1 : ℝ) / (x.1 : ℝ)) * (Λ x.2 / (x.2 : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [moebius_mul_log_eq n, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hn_eq : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
    rw [hn_eq]; ring
  let P : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  have hP_eq : ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
      ((μ x.1 : ℝ) / (x.1 : ℝ)) * (Λ x.2 / (x.2 : ℝ)) =
      ∑ p ∈ P, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => s.2) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hs
      obtain ⟨⟨hs1, hsN⟩, hprod, _⟩ := hs
      have h1 : 1 ≤ s.2.1 := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hprod; omega)
      have h2 : 1 ≤ s.2.2 := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hprod; omega)
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩⟩, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hs₁ hs₂
      have hfst : s₁.2.1 = s₂.2.1 := congrArg Prod.fst heq
      have hsnd : s₁.2.2 = s₂.2.2 := congrArg Prod.snd heq
      have h1 : s₁.1 = s₂.1 := by rw [← hs₁.2.1, ← hs₂.2.1, hfst, hsnd]
      exact Sigma.ext h1 (heq_of_eq heq)
    · intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨p.1 * p.2, p⟩, ?_, rfl⟩
      have hpos : 0 < p.1 * p.2 := Nat.mul_pos hp.1.1.1 hp.1.2.1
      simp [Nat.mem_divisorsAntidiagonal,
        Nat.succ_le_of_lt hpos, hp.2, hpos.ne']
    · intro s _; rfl
  let P1 := P.filter (fun p => p.1 ≤ X)
  let P2 := P.filter (fun p => ¬ p.1 ≤ X)
  have hP_split : ∑ p ∈ P, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) =
      (∑ p ∈ P1, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ))) +
      ∑ p ∈ P2, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 ≤ X) _).symm
  have hP1 : ∑ p ∈ P1, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Lsum (N / d) := by
    have hR : ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Lsum (N / d) =
        ∑ s ∈ (Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (N / d)),
          ((μ s.1 : ℝ) / (s.1 : ℝ)) * (Λ s.2 / (s.2 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => by unfold Lsum; rw [Finset.mul_sum]
    rw [hR]
    refine Finset.sum_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hs
      refine ⟨(s.1, s.2), ?_, rfl⟩
      simp only [P1, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hprod : s.1 * s.2 ≤ N := by
        calc s.1 * s.2 ≤ s.1 * (N / s.1) := Nat.mul_le_mul_left _ hs.2.2
          _ ≤ N := Nat.mul_div_le N s.1
      have hXle : X ≤ N := Nat.div_le_self N Y
      exact ⟨⟨⟨⟨hs.1.1, hs.1.2.trans hXle⟩, ⟨hs.2.1, hs.2.2.trans (Nat.div_le_self N s.1)⟩⟩, hprod⟩, hs.1.2⟩
    · intro p _; rfl
  have hP2 : ∑ p ∈ P2, ((μ p.1 : ℝ) / (p.1 : ℝ)) * (Λ p.2 / (p.2 : ℝ)) =
      ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X) := by
    have hR : ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X) =
        ∑ s ∈ (Finset.Icc 1 (Y - 1)).sigma (fun m => Finset.Ioc X (N / m)),
          ((μ s.2 : ℝ) / (s.2 : ℝ)) * (Λ s.1 / (s.1 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmY : m ≤ Y := by have := (Finset.mem_Icc.mp hm).2; omega
      have hXle : X ≤ N / m := Nat.div_le_div_left hmY hm1
      have hdiff : gSum (N / m) - gSum X = ∑ d ∈ Finset.Ioc X (N / m), (μ d : ℝ) / (d : ℝ) := by
        unfold gSum
        have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Ioc X (N / m)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
          omega
        have hunion : Finset.Icc 1 (N / m) = Finset.Icc 1 X ∪ Finset.Ioc X (N / m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_or_gt x X with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hXle⟩
            · exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩
        rw [hunion, Finset.sum_union hdisj]; ring
      rw [hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hR]
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
      have hXlt : X < p.1 := by omega
      have hNlt : N < p.1 * Y := (Nat.div_lt_iff_lt_mul hY).mp hXlt
      have hm_lt : p.2 < Y := by nlinarith [hp.1.2]
      refine ⟨⟨hp.1.1.2.1, by omega⟩, ⟨hXlt, (Nat.le_div_iff_mul_le hp.1.1.2.1).mpr hp.1.2⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.snd heq) (congrArg Sigma.fst heq)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hs
      refine ⟨(s.2, s.1), ?_, rfl⟩
      simp only [P2, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hprod : s.2 * s.1 ≤ N := (Nat.le_div_iff_mul_le hs.1.1).mp hs.2.2
      have hXpos : 1 ≤ X := Nat.div_pos hYN hY
      refine ⟨⟨⟨⟨by omega, hs.2.2.trans (Nat.div_le_self N s.1)⟩,
        ⟨hs.1.1, by omega⟩⟩, hprod⟩, by omega⟩
    · intro p _; rfl
  rw [hLHS, hP_eq, hP_split, hP1, hP2]
  ring

private lemma abel_moebius_log (X N : ℕ) (hX : 1 ≤ X) (hXN : X ≤ N) :
    ∑ n ∈ Finset.Ioc X N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      (gSum N - gSum X) * Real.log (N : ℝ) -
      ∑ n ∈ Finset.Ioc X (N - 1),
        (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
  induction N, hXN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc X (X - 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    simp
  | succ k hk ih =>
    have hIoc1 : Finset.Ioc X (k + 1) = insert (k + 1) (Finset.Ioc X k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc X k := by simp
    have hstep : gSum (k + 1) - gSum k = (μ (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold gSum
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]; ring
    rw [hIoc1, Finset.sum_insert hnot1, ih]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have h0 : Finset.Ioc X (X - 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      have h1 : Finset.Ioc X X = ∅ := by simp
      simp only [Nat.add_sub_cancel, h0, h1, Finset.sum_empty, sub_zero, sub_self, zero_mul, add_zero]
      have : (μ (X + 1) : ℝ) * Real.log ((X + 1 : ℕ) : ℝ) / ((X + 1 : ℕ) : ℝ) =
          (gSum (X + 1) - gSum X) * Real.log ((X + 1 : ℕ) : ℝ) := by
        rw [hstep]; ring
      exact this
    · have hIoc2 : Finset.Ioc X k = insert k (Finset.Ioc X (k - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ioc X (k - 1) := by simp; omega
      rw [Nat.add_sub_cancel, hIoc2, Finset.sum_insert hnot2]
      have hterm : (μ (k + 1) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
          (gSum (k + 1) - gSum k) * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [hstep]; ring
      rw [hterm]
      ring

private lemma master_identity (cL : ℝ) (N Y : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    let X := N / Y
    let Etilde := fun d : ℕ =>
      Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)
    gSum N * Real.log (N : ℝ) =
      -cL * gSum X +
      ∑ n ∈ Finset.Ioc X (N - 1),
        (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
      ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X) -
      ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Etilde d := by
  intro X Etilde
  have hX1 : 1 ≤ X := Nat.div_pos hYN hY
  have hXN : X ≤ N := Nat.div_le_self N Y
  have hhyp := sum_moebius_log_div_hyperbola N Y hY hYN
  have hsplit_LHS : ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      (∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) +
      ∑ n ∈ Finset.Ioc X N, (μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Ioc X N) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hu : Finset.Icc 1 N = Finset.Icc 1 X ∪ Finset.Ioc X N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hu, Finset.sum_union hdisj]
  have hL_expand :
      ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Lsum (N / d) =
        (Real.log (N : ℝ) + cL) * gSum X -
        (∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) +
        ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) * Etilde d := by
    unfold gSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by simp only [Etilde]; ring
  have habel := abel_moebius_log X N hX1 hXN
  linarith

private lemma Etilde_bound (cL C1 : ℝ) (_hC1 : 0 < C1)
    (hL : ∀ n : ℕ, 2 ≤ n → |Lsum n - (Real.log (n : ℝ) + cL)| ≤ C1 / (Real.log (n : ℝ)) ^ 4)
    (N d : ℕ) (hd : 1 ≤ d) (hNd : 2 ≤ N / d) :
    |Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)| ≤
      (C1 + 24) / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqpos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N / d by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 2 ≤ N := hNd.trans (Nat.div_le_self N d)
    exact_mod_cast (show 0 < N by omega)
  have hlogq : 0 < Real.log ((N / d : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N / d by omega))
  have hlog_err : |Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ))| ≤
      1 / ((N / d : ℕ) : ℝ) := by
    rw [← Real.log_div hNpos.ne' hdpos.ne']
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self N d
    have hlt : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hdpos]
      have : N ≤ (N / d + 1) * d := by
        have h := Nat.div_add_mod N d; have hm := Nat.mod_lt N hd; nlinarith
      exact_mod_cast this
    have hlog_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) :=
      Real.log_le_log hqpos hle
    rw [abs_of_nonpos (by linarith), neg_sub]
    calc Real.log ((N : ℝ) / (d : ℝ)) - Real.log ((N / d : ℕ) : ℝ)
        ≤ Real.log (((N / d : ℕ) : ℝ) + 1) - Real.log ((N / d : ℕ) : ℝ) := by
          linarith [Real.log_le_log (div_pos hNpos hdpos) hlt]
      _ ≤ 1 / ((N / d : ℕ) : ℝ) := by
          have := (log_succ_sub_log_bounds (N / d) (by omega)).2
          push_cast at this
          exact this
  have hinv_le : 1 / ((N / d : ℕ) : ℝ) ≤ 24 / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by
    have hexp := Real.pow_div_factorial_le_exp (Real.log ((N / d : ℕ) : ℝ)) hlogq.le 4
    rw [Real.exp_log hqpos] at hexp
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac] at hexp
    rw [div_le_div_iff₀ hqpos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 24)]
  have hdecomp : Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL) =
      (Lsum (N / d) - (Real.log ((N / d : ℕ) : ℝ) + cL)) +
      (Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ))) := by ring
  rw [hdecomp]
  calc |(Lsum (N / d) - (Real.log ((N / d : ℕ) : ℝ) + cL)) +
          (Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ)))|
      ≤ |Lsum (N / d) - (Real.log ((N / d : ℕ) : ℝ) + cL)| +
        |Real.log ((N / d : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (d : ℝ))| := abs_add_le _ _
    _ ≤ C1 / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 + 24 / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by
        linarith [hL (N / d) hNd]
    _ = (C1 + 24) / (Real.log ((N / d : ℕ) : ℝ)) ^ 4 := by ring

private lemma sqrt8_bounds_eventually (N1 : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
      3 ≤ Y ∧ N1 ≤ N / Y ∧
      (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / Y : ℕ) : ℝ) ∧
      (1 / 16 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
  refine (eventually_ge_atTop (max (2 ^ 32) ((2 * N1 + 4) ^ 2))).mono fun N hN => ?_
  dsimp only
  let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  have hN32 : 2 ^ 32 ≤ N := (le_max_left _ _).trans hN
  have hY4 : 4 ≤ Y := by
    have h1 : 2 ^ 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
    have h2 : 2 ^ 8 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt'.mpr (by omega)
    have h3 : 2 ^ 4 ≤ Y := Nat.le_sqrt'.mpr (by omega)
    omega
  have hY8_le : Y ^ 8 ≤ N := by
    have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le' _
    have h2 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
    have h3 : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' N
    calc Y ^ 8 = ((Y ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by gcongr
      _ ≤ (Nat.sqrt N) ^ 2 := by gcongr
      _ ≤ N := h3
  have hN_lt_2Y8 : N < (2 * Y) ^ 8 := by
    have h1 : Nat.sqrt (Nat.sqrt N) < (Y + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.sqrt (Nat.sqrt N))
    have h2 : Nat.sqrt N < (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.sqrt N)
    have h3 : N < (Nat.sqrt N + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' N
    have h2' : Nat.sqrt N + 1 ≤ ((Y + 1) ^ 2) ^ 2 := h2.trans_le (Nat.pow_le_pow_left h1 2)
    have h3' : N < (((Y + 1) ^ 2) ^ 2) ^ 2 := h3.trans_le (Nat.pow_le_pow_left h2' 2)
    calc N < (((Y + 1) ^ 2) ^ 2) ^ 2 := h3'
      _ = (Y + 1) ^ 8 := by ring
      _ ≤ (2 * Y) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hY_le_sq : Y ^ 2 ≤ N :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hY8_le
  have hNY_ge_N1 : N1 ≤ N / Y := by
    have hN_sq : (2 * N1 + 4) ^ 2 ≤ N := (le_max_right _ _).trans hN
    have hY_le_sqrt : Y ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hY_le_sq
    have hsq_ge : 2 * N1 + 4 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN_sq
    have : Y * N1 ≤ N :=
      (Nat.mul_le_mul hY_le_sqrt (by omega)).trans (Nat.sqrt_le N)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
  have hX_pow4 : N ^ 3 ≤ (N / Y) ^ 4 := by
    have hY4_le : Y ^ 4 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      calc Y ^ 4 * Y ^ 4 = Y ^ 8 := by ring
        _ ≤ N := hY8_le
    have hY_le_N2 : 2 * Y ≤ N := by
      have : Y ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hY_le_sq
      have hsq4 : 2 ^ 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
      have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      nlinarith
    have hNY_mul : N ≤ 2 * Y * (N / Y) := by
      have h := Nat.div_add_mod N Y
      have hm : N % Y < Y := Nat.mod_lt N (by omega)
      have hdiv_ge : 1 ≤ N / Y := Nat.div_pos (by omega) (by omega)
      nlinarith
    have hsq16 : 16 * Y ^ 4 ≤ N := by
      have hsqN : 2 ^ 16 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by omega)
      have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      nlinarith
    have hpow_step : N ^ 4 ≤ 16 * Y ^ 4 * (N / Y) ^ 4 := by
      calc N ^ 4 ≤ (2 * Y * (N / Y)) ^ 4 := Nat.pow_le_pow_left hNY_mul 4
        _ = 16 * Y ^ 4 * (N / Y) ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_left (by
      calc N * N ^ 3 = N ^ 4 := by ring
        _ ≤ 16 * Y ^ 4 * (N / Y) ^ 4 := hpow_step
        _ ≤ N * (N / Y) ^ 4 := Nat.mul_le_mul_right _ hsq16) (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogX : (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / Y : ℕ) : ℝ) := by
    have h1 : ((N : ℝ) ^ 3) ≤ (((N / Y : ℕ) : ℝ) ^ 4) := by exact_mod_cast hX_pow4
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith
  have hlogY : (1 / 16 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 : (N : ℝ) ≤ ((2 : ℝ) * (Y : ℝ)) ^ 8 := by exact_mod_cast hN_lt_2Y8.le
    have h2 := Real.log_le_log hNpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at h2
    have hlogY_ge : 2 * Real.log 2 ≤ Real.log (Y : ℝ) := by
      have : ((2 : ℝ) ^ 2) ≤ (Y : ℝ) := by exact_mod_cast (show 2 ^ 2 ≤ Y by omega)
      calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (Y : ℝ) := Real.log_le_log (by norm_num) this
    push_cast at h2; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ⟨by omega, hNY_ge_N1, hlogX, hlogY⟩

private lemma local_gain :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, 0 < B →
      (∀ n : ℕ, N / Nat.sqrt (Nat.sqrt (Nat.sqrt N)) ≤ n → n ≤ N →
        |gSum n| ≤ (4 / 3 : ℝ) * B / Real.log N) →
      |gSum N| * Real.log N ≤ (41/60:ℝ) * B + R / Real.log N ^ 3 := by
  obtain ⟨cL, C1, hC1, hL⟩ := Lsum_asymp
  let C3 : ℝ := |cL| + C1 / (Real.log 2) ^ 4
  let H := (4/3:ℝ)*|cL| + (8/3:ℝ)*C3
  refine ⟨131072*(C1+24),by positivity,?_⟩
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sqrt8_bounds_eventually 2,eventually_ge_atTop 16,
    hlog_inf.eventually_ge_atTop (60*H),hlog_inf.eventually_ge_atTop 1]
    with N hN hN16 hbig hone
  obtain ⟨hY3, hXN1, hlogX, hlogY⟩ := hN
  intro B hB hg_geX
  let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  let X := N / Y
  have hY1 : 1 ≤ Y := by omega
  have hYN : Y ≤ N := by
    have h1 : Y ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le_self _
    have h2 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h3 : Nat.sqrt N ≤ N := Nat.sqrt_le_self _
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hXpos : 1 ≤ X := Nat.div_pos hYN hY1
  have hxN : X ≤ N := Nat.div_le_self _ _
  have hsmall : ((4 / 3 : ℝ) * |cL| * B + (8 / 3 : ℝ) * B * C3) / Real.log N +
      (1 + Real.log N) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log N) ^ 4 ≤
      (1 / 60 : ℝ) * B + 131072*(C1+24)/Real.log N^3 := by
    apply add_le_add
    · rw [div_le_iff₀ hlogN]
      unfold H at hbig
      linarith only [mul_le_mul_of_nonneg_right hbig hB.le]
    · calc
        _ ≤ (2 * Real.log N) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log N) ^ 4 := by
          gcongr
          linarith
        _ = _ := by field_simp; ring
  have hT1 : |-cL * gSum X| ≤ (4 / 3 : ℝ) * |cL| * B / Real.log (N : ℝ) := by
    rw [abs_mul, abs_neg]
    calc |cL| * |gSum X| ≤ |cL| * ((4 / 3 : ℝ) * B / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hg_geX X le_rfl hxN) (abs_nonneg _)
      _ = (4 / 3 : ℝ) * |cL| * B / Real.log (N : ℝ) := by ring
  have hT2 : |∑ n ∈ Finset.Ioc X (N - 1),
      (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| ≤ (1 / 3 : ℝ) * B := by
    have hlog_sub_nn : ∀ n ∈ Finset.Ioc X (N - 1),
        0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := fun n hn => by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have := (log_succ_sub_log_bounds n hn1).1
      have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc |∑ n ∈ Finset.Ioc X (N - 1),
            (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))|
        ≤ ∑ n ∈ Finset.Ioc X (N - 1),
            |gSum n - gSum X| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          rw [abs_mul, abs_of_nonneg (hlog_sub_nn n hn)]
      _ ≤ ∑ n ∈ Finset.Ioc X (N - 1),
            ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnX : X ≤ n := (Finset.mem_Ioc.mp hn).1.le
          have hdiff : |gSum n - gSum X| ≤ (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by
            calc |gSum n - gSum X| ≤ |gSum n| + |gSum X| := abs_sub _ _
              _ ≤ (4 / 3 : ℝ) * B / Real.log (N : ℝ) + (4 / 3 : ℝ) * B / Real.log (N : ℝ) := by
                  linarith [hg_geX n hnX ((Finset.mem_Ioc.mp hn).2.trans (Nat.sub_le _ _)), hg_geX X le_rfl hxN]
              _ = (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right hdiff (hlog_sub_nn n hn)
      _ = ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) *
            ∑ n ∈ Finset.Ioc X (N - 1), (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) * ((1 / 8 : ℝ) * Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have htel : ∀ M, X ≤ M →
              ∑ n ∈ Finset.Ioc X M, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
                Real.log ((M + 1 : ℕ) : ℝ) - Real.log ((X + 1 : ℕ) : ℝ) := by
            intro M hM
            induction M, hM using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hsp : Finset.Ioc X (m + 1) = insert (m + 1) (Finset.Ioc X m) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp), ih]; ring
          have hXleN1 : X ≤ N - 1 := by
            have : N / Y < N := Nat.div_lt_self (by omega) (by omega)
            omega
          rw [htel (N - 1) hXleN1, Nat.sub_add_cancel (by omega)]
          have hN_lt : (N : ℝ) < ((X + 1 : ℕ) : ℝ) * (Y : ℝ) := by
            have : N < (N / Y + 1) * Y := by
              have h := Nat.div_add_mod N Y; have hm := Nat.mod_lt N hY1; nlinarith
            exact_mod_cast this
          have hY8_le : ((Y : ℝ) ^ 8) ≤ (N : ℝ) := by
            have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le' _
            have h2 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
            have h3 : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' _
            have hY8 : Y ^ 8 ≤ N := by
              calc Y ^ 8 = ((Y ^ 2) ^ 2) ^ 2 := by ring
                _ ≤ ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by gcongr
                _ ≤ (Nat.sqrt N) ^ 2 := by gcongr
                _ ≤ N := h3
            exact_mod_cast hY8
          have hlogY_le : Real.log (Y : ℝ) ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) := by
            have h2 := Real.log_le_log (by positivity) hY8_le
            rw [Real.log_pow] at h2
            push_cast at h2; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          have hdiff_le : Real.log (N : ℝ) - Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log (Y : ℝ) := by
            have h2 := Real.log_le_log hNpos hN_lt.le
            have hX1ne : ((X + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hYne : (Y : ℝ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 by omega)
            rw [Real.log_mul hX1ne hYne] at h2
            linarith
          linarith
      _ = (1 / 3 : ℝ) * B := by field_simp [hlogN.ne']
  have hT3 : |∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X)| ≤
      (1 / 3 : ℝ) * B + (8 / 3 : ℝ) * B * C3 / Real.log (N : ℝ) := by
    have hL_bd : Lsum (Y - 1) ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) + C3 := by
      have hY1_2 : 2 ≤ Y - 1 := by omega
      have hLY := hL (Y - 1) hY1_2
      have hlog_ge : Real.log 2 ≤ Real.log ((Y - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hY1_2)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogY1_le : Real.log ((Y - 1 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) := by
        have hY8 : Y ^ 8 ≤ N := by
          have h1 : Y ^ 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le' _
          have h2 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := Nat.sqrt_le' _
          have h3 : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' _
          calc Y ^ 8 = ((Y ^ 2) ^ 2) ^ 2 := by ring
            _ ≤ ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by gcongr
            _ ≤ (Nat.sqrt N) ^ 2 := by gcongr
            _ ≤ N := h3
        have hle : ((Y - 1 : ℕ) : ℝ) ^ 8 ≤ (N : ℝ) := by
          have : (Y - 1) ^ 8 ≤ Y ^ 8 := Nat.pow_le_pow_left (by omega) 8
          exact_mod_cast this.trans hY8
        have hY1pos : (0 : ℝ) < ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Y - 1 by omega)
        have h2 := Real.log_le_log (pow_pos hY1pos 8) hle
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      have hC1_le : C1 / (Real.log ((Y - 1 : ℕ) : ℝ)) ^ 4 ≤ C1 / (Real.log 2) ^ 4 :=
        div_le_div_of_nonneg_left hC1.le (by positivity) (pow_le_pow_left₀ hlog2.le hlog_ge 4)
      have hab := (abs_le.mp hLY).2
      have hcL_le : cL ≤ |cL| := le_abs_self cL
      simp only [C3]; linarith
    calc |∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X)|
        ≤ ∑ m ∈ Finset.Icc 1 (Y - 1), (Λ m / (m : ℝ)) * |gSum (N / m) - gSum X| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
      _ ≤ ∑ m ∈ Finset.Icc 1 (Y - 1), (Λ m / (m : ℝ)) * ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmY : m ≤ Y := by have := (Finset.mem_Icc.mp hm).2; omega
          have hXle : X ≤ N / m := Nat.div_le_div_left hmY hm1
          have hdiff : |gSum (N / m) - gSum X| ≤ (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by
            calc |gSum (N / m) - gSum X| ≤ |gSum (N / m)| + |gSum X| := abs_sub _ _
              _ ≤ (4 / 3 : ℝ) * B / Real.log (N : ℝ) + (4 / 3 : ℝ) * B / Real.log (N : ℝ) := by
                  linarith [hg_geX (N / m) hXle (Nat.div_le_self _ _), hg_geX X le_rfl hxN]
              _ = (8 / 3 : ℝ) * B / Real.log (N : ℝ) := by ring
          exact mul_le_mul_of_nonneg_left hdiff
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ = Lsum (Y - 1) * ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) := by
          rw [← Finset.sum_mul]; rfl
      _ ≤ ((1 / 8 : ℝ) * Real.log (N : ℝ) + C3) * ((8 / 3 : ℝ) * B / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_bd (by positivity)
      _ = (1 / 3 : ℝ) * B + (8 / 3 : ℝ) * B * C3 / Real.log (N : ℝ) := by
          field_simp [hlogN.ne']
  have hT4 : |∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) *
      (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))| ≤
      (1 + Real.log (N : ℝ)) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 := by
    calc |∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) *
            (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))|
        ≤ ∑ d ∈ Finset.Icc 1 X, (1 / (d : ℝ)) *
            ((C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdX : d ≤ X := (Finset.mem_Icc.mp hd).2
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have hNd_ge : Y ≤ N / d := by
            rw [Nat.le_div_iff_mul_le hd1]
            calc Y * d ≤ Y * (N / Y) := Nat.mul_le_mul_left _ hdX
              _ ≤ N := Nat.mul_div_le N Y
          have hNd2 : 2 ≤ N / d := by omega
          have hE := Etilde_bound cL C1 hC1 hL N d hd1 hNd2
          have hlog_ge : (1 / 16 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / d : ℕ) : ℝ) :=
            hlogY.trans (Real.log_le_log (by exact_mod_cast hY1) (by exact_mod_cast hNd_ge))
          have hE' : |Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL)| ≤
              (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 :=
            hE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hlog_ge 4))
          rw [abs_mul, abs_div, abs_of_pos hdpos]
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
          exact mul_le_mul (div_le_div_of_nonneg_right hmu hdpos.le) hE' (abs_nonneg _) (by positivity)
      _ = harm X * ((C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          rw [← Finset.sum_mul]; rfl
      _ ≤ (1 + Real.log (N : ℝ)) * ((C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (harm_le_one_add_log X hXpos).trans (by
            linarith [Real.log_le_log (by exact_mod_cast hXpos)
              (show (X : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.div_le_self N Y)])
      _ = (1 + Real.log (N : ℝ)) * (C1 + 24) / ((1 / 16 : ℝ) * Real.log (N : ℝ)) ^ 4 := by ring
  have hm := master_identity cL N Y hY1 hYN
  have habs_g : |gSum N * Real.log (N : ℝ)| = |gSum N| * Real.log (N : ℝ) := by
    rw [abs_mul, abs_of_pos hlogN]
  rw [← habs_g, hm]
  set A1 := -cL * gSum X
  set A2 := ∑ n ∈ Finset.Ioc X (N - 1),
      (gSum n - gSum X) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
  set A3 := ∑ m ∈ Finset.Icc 1 (Y - 1), Λ m / (m : ℝ) * (gSum (N / m) - gSum X)
  set A4 := ∑ d ∈ Finset.Icc 1 X, (μ d : ℝ) / (d : ℝ) *
      (Lsum (N / d) - (Real.log (N : ℝ) - Real.log (d : ℝ) + cL))
  have htri : |A1 + A2 - A3 - A4| ≤ |A1| + |A2| + |A3| + |A4| := by
    calc |A1 + A2 - A3 - A4| ≤ |A1 + A2 - A3| + |A4| := abs_sub _ _
      _ ≤ |A1 + A2| + |A3| + |A4| := by linarith [abs_sub (A1 + A2) A3]
      _ ≤ |A1| + |A2| + |A3| + |A4| := by linarith [abs_add_le A1 A2]
  have hcomb : (4 / 3 : ℝ) * |cL| * B / Real.log (N : ℝ) +
      (8 / 3 : ℝ) * B * C3 / Real.log (N : ℝ) =
      ((4 / 3 : ℝ) * |cL| * B + (8 / 3 : ℝ) * B * C3) / Real.log (N : ℝ) := by ring
  linarith
end HLTypeIbTail

namespace HLTypeIbTail
open Finset Filter
open scoped Topology

private lemma window_log :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N / Nat.sqrt (Nat.sqrt (Nat.sqrt N)) ≤ n →
      (6/7:ℝ)*Real.log N ≤ Real.log n := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop (56*Real.log 2)]
    with N hn hl
  let Y := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  have hy : 1 ≤ Y := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    norm_num; omega
  have hys : Y ^ 8 ≤ N := by
    calc
      _ = ((Y^2)^2)^2 := by ring
      _ ≤ ((Nat.sqrt (Nat.sqrt N))^2)^2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.sqrt_le' _) _) _
      _ ≤ (Nat.sqrt N)^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
      _ ≤ N := Nat.sqrt_le' _
  have hYN : Y ≤ N := (Nat.le_self_pow (by decide : 8 ≠ 0) Y).trans hys
  intro n h
  change N / Y ≤ n at h
  have hn1 : 1 ≤ n := le_trans (show 1 ≤ N/Y from Nat.div_pos hYN hy) h
  have hY : (0:ℝ) < Y := by exact_mod_cast hy
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hbound : N ≤ Y * (2*n) := (Nat.lt_mul_div_succ N hy).le.trans
    (Nat.mul_le_mul_left _ (show N/Y+1 ≤ 2*n by omega))
  have h1 := Real.log_le_log hN (by exact_mod_cast hbound : (N:ℝ) ≤ (Y:ℝ)*(2*n))
  have h2 := Real.log_le_log (by positivity : 0 < (Y:ℝ)^8)
    (by exact_mod_cast hys : (Y:ℝ)^8 ≤ N)
  rw [Real.log_mul hY.ne' (by positivity), Real.log_mul (by norm_num) hn'.ne'] at h1
  rw [Real.log_pow,Nat.cast_ofNat] at h2
  linarith only [h1,h2,hl]
end HLTypeIbTail

namespace HLTypeIbTail
open Finset Filter
open scoped Topology

private lemma of_record_bound (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) {A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ N : ℕ in atTop, (∀ n, n ≤ N → F n ≤ F N) → F N ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, F n ≤ C := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp h
  refine ⟨A + ∑ i ∈ range M, F i, add_pos_of_pos_of_nonneg ha (sum_nonneg fun i _ => hF i), ?_⟩
  intro n
  obtain ⟨m,hmem,hh⟩ := exists_max_image (range (n+1)) F ⟨n,mem_range.mpr (by omega)⟩
  refine (hh n (mem_range.mpr (by omega))).trans ?_
  by_cases he : M ≤ m
  · refine le_add_of_le_of_nonneg (hm m he ?_) (sum_nonneg fun i _ => hF i)
    intro j hj
    exact hh j (mem_range.mpr (lt_of_le_of_lt hj (mem_range.mp hmem)))
  · exact le_add_of_nonneg_of_le ha.le (single_le_sum (f:=F) (fun i _ => hF i)
      (mem_range.mpr (lt_of_not_ge he)))

/-- A uniform inverse fourth power of log for the harmonic Möbius sum. -/

private theorem gSum_rate_of_gain
    (gain : ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, 0 < B →
      (∀ n : ℕ, N / Nat.sqrt (Nat.sqrt (Nat.sqrt N)) ≤ n → n ≤ N →
        |gSum n| ≤ (4 / 3 : ℝ) * B / Real.log N) →
      |gSum N| * Real.log N ≤ (41/60:ℝ) * B + R / Real.log N ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |gSum n| * Real.log n ^ 4 ≤ C := by
  obtain ⟨R,hr,hg⟩ := gain
  let F : ℕ → ℝ := fun n => |gSum n| * Real.log n ^ 4
  apply of_record_bound F (fun _ => by unfold F; positivity)
    (by positivity : (0:ℝ) < 20 * R)
  filter_upwards [hg,window_log,eventually_ge_atTop 2] with N hN hwin hn
  intro hmax
  by_cases ha : F N ≤ 0
  · exact ha.trans (by positivity)
  have hpos := lt_of_not_ge ha
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let B := (3/4:ℝ) * (7/6:ℝ)^4 * F N / Real.log N ^ 3
  have he : 0 < B := by unfold B; positivity
  have hh : ∀ n : ℕ, N / Nat.sqrt (Nat.sqrt (Nat.sqrt N)) ≤ n → n ≤ N →
      |gSum n| ≤ (4 / 3 : ℝ) * B / Real.log N := by
    intro n hlw hu
    have hl' := hwin n hlw
    have hf : |gSum n| * ((6/7:ℝ) * Real.log N)^4 ≤ F N :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl' 4)
        (abs_nonneg _)).trans (hmax n hu)
    calc
      _ ≤ F N / ((6/7:ℝ)*Real.log N)^4 :=
        (le_div_iff₀ (by positivity)).mpr hf
      _ = _ := by unfold B; field_simp
  have hc := mul_le_mul_of_nonneg_right (hN B he hh) (by positivity : 0 ≤ Real.log N^3)
  have hb : F N ≤ (41/60:ℝ)*((3/4:ℝ)*(7/6:ℝ)^4)*F N + R := by
    calc
      F N = |gSum N| * Real.log N*Real.log N ^ 3 := by unfold F; ring
      _ ≤ _ := hc
      _ = _ := by unfold B; field_simp
  linarith only [hb,hr]
end HLTypeIbTail

namespace HLTypeIbTail
open Finset Filter
open scoped Topology

private lemma harmonic_zero
    (h : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |gSum n| * Real.log n ^ 4 ≤ C) :
    Tendsto (fun N : ℕ => gSum N * Real.log N) atTop (𝓝 0) := by
  obtain ⟨C,hC,hg⟩ := h
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).comp ht
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht.eventually_gt_atTop 0,hpow.eventually_gt_atTop (C/ε)]
    with n hn hne
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hn]
  have he' : C < Real.log n ^ 3 * ε := (div_lt_iff₀ he).mp hne
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ Real.log n ^ 3)
  linarith only [hg n,he']
end HLTypeIbTail

namespace HLTypeIbTail
open Filter
open scoped Topology

theorem gSum_rate : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |gSum n| * Real.log n ^ 4 ≤ C :=
  gSum_rate_of_gain local_gain

lemma tendsto_gSum_mul_log :
    Tendsto (fun N : ℕ => gSum N * Real.log (N : ℝ)) atTop (𝓝 0) :=
  harmonic_zero gSum_rate
end HLTypeIbTail
end

section
namespace TwinMain
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def a : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then (μ n : ℝ) * n / n.totient else 0, by simp⟩

def u : ArithmeticFunction ℝ := a * ζ

def c (n : ℕ) : ℝ := u n / n

def major (n : ℕ) : ℝ := |c n| * Real.sqrt n

lemma a_apply (n : ℕ) : a n = if Odd n then (μ n : ℝ) * n / n.totient else 0 := rfl

lemma a_mul : a.IsMultiplicative := by
  constructor
  · simp [a_apply]
  intro m n h
  rw [a_apply, a_apply, a_apply, Nat.totient_mul h,
    isMultiplicative_moebius.map_mul_of_coprime h]
  push_cast
  simp only [Nat.odd_mul]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [hm,hn]; ring

lemma u_mul : u.IsMultiplicative := a_mul.mul isMultiplicative_zeta.natCast

lemma c_mul {m n : ℕ} (h : m.Coprime n) : c (m*n) = c m * c n := by
  rw [c, c, c, u_mul.map_mul_of_coprime h, Nat.cast_mul]
  ring

@[simp] lemma c_one : c 1 = 1 := by simp [c, u_mul.map_one]

@[simp] lemma c_zero : c 0 = 0 := by simp [c]

lemma major_mul {m n : ℕ} (h : m.Coprime n) :
    major (m*n) = major m * major n := by
  unfold major
  rw [c_mul h, abs_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  ring

lemma major_nn (n : ℕ) : 0 ≤ major n := by unfold major; positivity

@[simp] lemma major_one : major 1 = 1 := by simp [major]

@[simp] lemma major_zero : major 0 = 0 := by simp [major]

def beta (p : ℕ) : ℝ := if p = 2 then 1 else -1 / ((p:ℝ)-1)

lemma a_prime {p : ℕ} (hp : p.Prime) : a p + 1 = beta p := by
  rcases hp.eq_two_or_odd with h|h
  · subst p; norm_num [a_apply,beta]
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : p ≠ 2 := by intro he; subst p; norm_num at h
  rw [a_apply, if_pos (hp.odd_of_ne_two hp2), moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, beta, if_neg hp2]
  push_cast
  field_simp [show (p:ℝ) - 1 ≠ 0 by linarith]
  ring

lemma u_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    u (p^(j+1)) = beta p := by
  unfold u
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have hz : (∑ i ∈ range (j+1), a (p^(i+1))) = a p := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [a_apply, moebius_apply_prime_pow hp (Nat.succ_ne_zero i),hi]
    · simp
  rw [hz, pow_zero, a_mul.map_one, a_prime hp]

lemma c_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    c (p^(j+1)) = beta p * ((p:ℝ)⁻¹)^(j+1) := by
  rw [c,u_prime_pow hp,Nat.cast_pow,inv_pow,div_eq_mul_inv]

lemma major_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    major (p^(j+1)) = |beta p| * (Real.sqrt p)⁻¹ ^ (j+1) := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hsq := Real.sq_sqrt h0.le
  have hs : Real.sqrt ((p:ℝ) ^ (j+1)) = (Real.sqrt p) ^ (j+1) := by
    calc
      _ = Real.sqrt (((Real.sqrt p)^(j+1))^2) := by rw [← pow_mul,mul_comm, pow_mul, hsq]
      _ = _ := Real.sqrt_sq (by positivity)
  rw [major,c_prime_pow hp,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹ ^ (j+1)),
    Nat.cast_pow,hs, mul_assoc, ← mul_pow]
  have h : (p:ℝ)⁻¹ * Real.sqrt p = (Real.sqrt p)⁻¹ := by
    field_simp
    exact hsq
  rw [h]
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

lemma series_pow {f : ℕ → ℝ} {t b : ℝ} (ht : 1 < t) (h0 : f 0 = 1)
    (hs : ∀ j : ℕ, f (j+1) = b * (t⁻¹)^(j+1)) :
    HasSum f (1 + b / (t - 1)) := by
  have ht0 : 0 < t := by linarith
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr ht0.le)
    (inv_lt_one_of_one_lt₀ ht)).mul_left (b * t⁻¹)
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, h0]
  have he : (1 + b / (t - 1)) - 1 = b * t⁻¹ * (1 - t⁻¹)⁻¹ := by
    have : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
    field_simp
    ring
  rw [he]
  refine h.congr_fun fun j => ?_
  rw [hs, pow_succ]
  ring

lemma major_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => major (p^j)) (1 + |beta p| / (Real.sqrt p - 1)) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact series_pow (by simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) hp1)
    (by simp) (major_prime_pow hp)

lemma major_factor {p : ℕ} (hp : p.Prime) :
    1 + |beta p| / (Real.sqrt p - 1) ≤
      Real.exp (8 * (1 / ((p:ℝ)^(3/2:ℝ)))) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hs := Real.sq_sqrt hp0.le
  have ht := Real.sqrt_nonneg (p:ℝ)
  have hs1 : (4/3:ℝ) < Real.sqrt p := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hb : |beta p| ≤ 2 / (p:ℝ) := by
    unfold beta
    split
    · subst p; norm_num
    · rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith : 0 < (p:ℝ) - 1),
        div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) hp0]
      linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm 1, add_le_add_iff_right, show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hp0,Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine le_trans (div_le_div_of_nonneg_right hb (by linarith)) ?_
  have hr : 0 < Real.sqrt p - 1 := by linarith
  field_simp
  linarith
end
end TwinMain

namespace TwinMain
open Filter Finset
open scoped Topology
noncomputable section

lemma major_summable : Summable major := by
  let B := fun n : ℕ => 8 * (1 / ((n:ℝ)^(3/2:ℝ)))
  have hB : Summable B := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ) < 3/2)).mul_left 8
  have hB0 : ∀ n, 0 ≤ B n := fun _ => by unfold B; positivity
  refine summable_of_sum_range_le (c := Real.exp (∑' n, B n)) major_nn ?_
  intro N
  have hf : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖major (p ^ j)‖) := by
    intro p hp
    exact (major_series hp).summable.norm
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    major_one major_mul hf N).2
  have hi : HasSum (N.smoothNumbers.indicator major)
      (∏ p ∈ N.primesBelow, ∑' j : ℕ, major (p ^ j)) :=
    hasSum_subtype_iff_indicator.mp hs
  calc
    _ = ∑ n ∈ range N, N.smoothNumbers.indicator major n := by
      apply sum_congr rfl
      intro n hn
      rcases n.eq_zero_or_pos with h | h
      · simp [h,Set.indicator]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt h (mem_range.mp hn))]
    _ ≤ ∑' n, N.smoothNumbers.indicator major n := by
      refine hi.summable.sum_le_tsum _ fun n _ => ?_
      by_cases hn : n ∈ N.smoothNumbers <;> simp [hn, major_nn]
    _ = _ := hi.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (B p) := by
      refine prod_le_prod (fun p _ => tsum_nonneg fun _ => major_nn _) ?_
      intro p hp
      have h := (Nat.mem_primesBelow.mp hp).2
      rw [(major_series h).tsum_eq]
      exact major_factor h
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      exact hB.sum_le_tsum _ fun _ _ => hB0 _

lemma c_abs_summable : Summable (fun n => |c n|) := by
  refine major_summable.of_nonneg_of_le (fun n => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast h))

lemma c_log_summable : Summable (fun n => |c n| * Real.log n) := by
  refine (major_summable.mul_left 2).of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)) ?_
  intro n
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn)
  rw [Real.log_sqrt hn.le] at hs
  unfold major
  linarith only [mul_le_mul_of_nonneg_left
    (by linarith : Real.log n ≤ 2 * Real.sqrt n) (abs_nonneg (c n))]

def singular : ℝ := ∑' n : ℕ, c n
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

lemma hyperbola (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d (n/d) =
    ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N/d), F d k := by
  have he : (∑ p ∈ (Icc 1 N).sigma (fun n => n.divisors), F p.2 (p.1 / p.2)) =
      ∑ q ∈ (Icc 1 N).sigma (fun d => Icc 1 (N/d)), F q.1 q.2 := by
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hp1, hpN⟩, hdvd, _⟩ := hp
      have hd0 : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
      refine ⟨⟨hd0, hdle.trans hpN⟩, ⟨Nat.div_pos hdle hd0, Nat.div_le_div_right hpN⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd heq
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.1 / p₁.2 * p₁.2 := (Nat.div_mul_cancel hp₁.2.1).symm
          _ = p₂.1 / p₂.2 * p₂.2 := by rw [hq, h2]
          _ = p₂.1 := Nat.div_mul_cancel hp₂.2.1
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hle : q.1 * q.2 ≤ N := by
          calc q.1 * q.2 ≤ q.1 * (N / q.1) := Nat.mul_le_mul_left _ hq.2.2
            _ ≤ N := Nat.mul_div_le N q.1
        refine ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hle⟩, dvd_mul_right _ _, (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hq.1.1))
    · intro p _; rfl
  simpa only [Finset.sum_sigma] using he

def b (d : ℕ) : ℝ := (μ d : ℝ) / d

lemma reciprocal {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, b d * harm (N/d) = 1 := by
  unfold harm
  simp_rw [mul_sum]
  rw [← hyperbola N (fun d k => b d * (1/(k:ℝ)))]
  have eq : ∀ n ∈ Icc 1 N, (∑ d ∈ n.divisors, b d * (1/((n/d:ℕ):ℝ))) =
      (∑ d ∈ n.divisors, (μ d : ℝ)) / n := by
    intro n hn
    rw [sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    rw [b, Nat.cast_div (Nat.mem_divisors.mp hd).1 hd0.ne']
    field_simp
  rw [sum_congr rfl eq, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hN⟩)]
  · simp
  intro n _ hn
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
  simp [hn]

lemma g_inc (n : ℕ) : gSum (n+1) - gSum n = b (n+1) := by
  rw [gSum, gSum, sum_Icc_succ_top (by omega : 1 ≤ n+1), add_sub_cancel_left]
  rfl

lemma decreasing {A N : ℕ} (ha : A ≤ N) (f : ℕ → ℝ) {B H : ℝ}
    (hh : 0 ≤ H) (hb : f A ≤ B)
    (hf : ∀ n, A ≤ n → n < N → f (n+1) ≤ f n)
    (hf' : 0 ≤ f N)
    (hg : ∀ n, A ≤ n → |gSum n| ≤ H) :
    |∑ d ∈ Ioc A N, b d * f d| ≤ 2 * B * H := by
  have key : ∀ n, A ≤ n → n ≤ N →
      |(∑ d ∈ Ioc A n, b d * f d) - gSum n * f n| ≤ (2*B-f n)*H := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have hnn : 0 ≤ f A := by
        have aux : ∀ j, A ≤ j → j ≤ N → f j ≤ f A := by
          intro j hj
          induction j,hj using Nat.le_induction with
          | base => exact fun _ => le_rfl
          | succ j hj ih => exact fun h => (hf j hj (by omega)).trans (ih (by omega))
        exact hf'.trans (aux N ha le_rfl)
      rw [Ioc_self, sum_empty,zero_sub,abs_neg,abs_mul,abs_of_nonneg hnn]
      linarith only [mul_le_mul_of_nonneg_right hb hh,
        mul_le_mul_of_nonneg_right (hg A le_rfl) hnn]
    | succ n hn ih =>
      intro h
      have hmono := hf n hn h
      rw [sum_Ioc_succ_top hn, ← g_inc]
      have he : (∑ d ∈ Ioc A n, b d * f d) + (gSum (n+1)-gSum n) * f (n+1) -
          gSum (n+1) * f (n+1) = ((∑ d ∈ Ioc A n, b d * f d) - gSum n * f n) +
          gSum n * (f n - f (n+1)) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hmono)]
      linarith only [ih (by omega),mul_le_mul_of_nonneg_right (hg n hn) (sub_nonneg.mpr hmono)]
  have h := abs_add_le ((∑ d ∈ Ioc A N, b d * f d) - gSum N * f N) (gSum N * f N)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hf'] at h
  linarith only [h, key N ha le_rfl, mul_le_mul_of_nonneg_right (hg N ha) hf']
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma quotient_log {N d : ℕ} (hd : 1 ≤ d) (hle : d ≤ N) :
    0 ≤ (Real.log N - Real.log d) - Real.log (N/d : ℕ) ∧
    (Real.log N - Real.log d) - Real.log (N/d : ℕ) ≤ 1 / ((N/d:ℕ):ℝ) := by
  have hk := Nat.div_pos hle hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : (0:ℝ) < N := by exact_mod_cast (hd.trans hle)
  have hk0 : (0:ℝ) < ((N/d:ℕ):ℝ) := by exact_mod_cast hk
  have hleft := Nat.cast_div_le (α := ℝ) (m := N) (n := d)
  have hright : (N:ℝ)/d ≤ (((N/d+1:ℕ)):ℝ) := by
    rw [div_le_iff₀ hd0]
    exact_mod_cast (by simpa [mul_comm] using (Nat.lt_mul_div_succ N hd).le :
        N ≤ (N/d+1)*d)
  rw [← Real.log_div hn0.ne' hd0.ne']
  exact ⟨sub_nonneg.mpr (Real.log_le_log hk0 hleft),
    (sub_le_sub_right (Real.log_le_log (div_pos hn0 hd0) hright) _).trans
      (log_succ_sub_log_bounds _ hk).2⟩

lemma harm_term {N d : ℕ} (hd : 1 ≤ d) (hle : d ≤ N) (γ : ℝ)
    (hγ : ∀ j : ℕ, 1 ≤ j → |harm j - Real.log j - γ| ≤ (1:ℝ)/j) :
    |b d * (harm (N/d) - (Real.log N - Real.log d) - γ)| ≤ 4 / (N:ℝ) := by
  let k := N/d
  have hk : 1 ≤ k := Nat.div_pos hle hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : (0:ℝ) < N := by exact_mod_cast (hd.trans hle)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have he : (N:ℝ) ≤ 2*(k:ℝ)*d := by
    have huv : N ≤ (k+1)*d := by
      simpa [k,mul_comm] using (Nat.lt_mul_div_succ N hd).le
    exact_mod_cast huv.trans (Nat.mul_le_mul_right d (by omega : k+1 ≤ 2*k))
  have hm : |b d| ≤ 1 / (d:ℝ) := by
    rw [b,abs_div,abs_of_pos hd0]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))) hd0.le
  obtain ⟨hpos,hq⟩ := quotient_log hd hle
  have hw : |harm k - (Real.log N - Real.log d) - γ| ≤ 2 / (k:ℝ) := by
    rw [show harm k - (Real.log N - Real.log d) - γ =
        (harm k - Real.log k - γ) - (Real.log N - Real.log d - Real.log k) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hpos]
    exact (add_le_add (hγ k hk) hq).trans (le_of_eq (by change 1 / (k:ℝ) + 1 / k = _; ring))
  rw [abs_mul]
  refine (mul_le_mul hm hw (abs_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith

lemma harm_initial {A N : ℕ} (ha : A ≤ N) (γ : ℝ)
    (hγ : ∀ j : ℕ, 1 ≤ j → |harm j - Real.log j - γ| ≤ (1:ℝ)/j) :
    |(∑ d ∈ Icc 1 A, b d * harm (N/d)) -
     (∑ d ∈ Icc 1 A, b d * (Real.log N - Real.log d)) - γ * gSum A| ≤
      (A:ℝ) * (4/(N:ℝ)) := by
  change |(∑ d ∈ Icc 1 A, b d * harm (N/d)) - _ - γ * (∑ d ∈ Icc 1 A, b d)| ≤ _
  rw [mul_comm γ, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 A, 4 / (N:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [← mul_sub, ← mul_sub]
      exact harm_term (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans ha) γ hγ
    _ = _ := by simp [Nat.card_Icc]

def G (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, b d * (Real.log N - Real.log d)

lemma g_tendsto : Tendsto gSum atTop (𝓝 0) := by
  have h := tendsto_gSum_mul_log.div_atTop (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast hn)).ne'

lemma split_sum {A N : ℕ} (ha : A ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 A, f d) + (∑ d ∈ Ioc A N, f d) = ∑ d ∈ Icc 1 N, f d := by
  rw [← sum_union]
  · congr 1
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  · rw [disjoint_left]
    exact fun d h h' => (not_lt.mpr (mem_Icc.mp h).2) (mem_Ioc.mp h').1
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma tendsto_root : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k*k)] with n hn
  exact Nat.le_sqrt.mpr hn

lemma limit_cost {N : ℕ} (hn : 2 ≤ N.sqrt) {γ ε : ℝ} (he : 0 < ε)
    (hγ : ∀ j : ℕ, 1 ≤ j → |harm j - Real.log j - γ| ≤ (1:ℝ)/j)
    (hg : ∀ n : ℕ, N.sqrt ≤ n → |gSum n * Real.log n| ≤ ε)
    (hl : 1 ≤ Real.log N.sqrt) :
    |G N - 1| ≤ 4 / (N.sqrt:ℝ) + |γ * gSum N.sqrt| + 20 * ε := by
  let A := N.sqrt
  have ha : A ≤ N := Nat.sqrt_le_self _
  have hA : 2 ≤ A := hn
  have hA0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hN : 1 ≤ N := by omega
  have hn0 : (0:ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < Real.log A := lt_of_lt_of_le one_pos hl
  have hN4 : N ≤ A^4 := by
    have h : N < (A+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self A)
    have h' : A+1 ≤ A^2 := by nlinarith
    exact h.le.trans (by simpa only [← pow_mul] using Nat.pow_le_pow_left h' 2)
  have hl4 : Real.log N ≤ 4*Real.log A := by
    have h := Real.log_le_log hn0 (by exact_mod_cast hN4 : (N:ℝ) ≤ (A:ℝ)^4)
    simpa using h
  have hj : ∀ n : ℕ, A ≤ n → |gSum n| ≤ ε / Real.log A := by
    intro n hna
    have hn' := Real.log_le_log hA0 (by exact_mod_cast hna : (A:ℝ) ≤ n)
    have h := hg n hna
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)] at h
    exact (le_div_iff₀ hl0).mpr ((mul_le_mul_of_nonneg_left hn' (abs_nonneg _)).trans h)
  have ht : 2 * (5 * Real.log A) * (ε / Real.log A) = 10 * ε := by field_simp; ring
  have hh : |∑ d ∈ Ioc A N, b d * harm (N/d)| ≤ 10 * ε := by
    rw [← ht]
    refine decreasing ha (fun d => harm (N/d)) (by positivity) ?_ ?_ ?_ hj
    · have h := harm_le_one_add_log (N/A) (Nat.div_pos ha (by omega))
      have ht' := Real.log_le_log (by exact_mod_cast Nat.div_pos ha (by omega : 0 < A) :
        (0:ℝ) < ((N/A:ℕ):ℝ)) (by exact_mod_cast Nat.div_le_self N A : ((N/A:ℕ):ℝ) ≤ N)
      linarith only [h, ht', hl4, hl]
    · intro d hd _
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
        (Nat.div_le_div_left (by omega : d ≤ d+1) (by omega))) (fun _ _ _ => by positivity)
    · exact sum_nonneg (fun _ _ => by positivity)
  have hh' : |∑ d ∈ Ioc A N, b d * (Real.log N - Real.log d)| ≤ 10 * ε := by
    rw [← ht]
    refine decreasing ha (fun d => Real.log N - Real.log d) (by positivity) ?_ ?_ ?_ hj
    · linarith only [hl4,hl0]
    · intro d hd _
      exact sub_le_sub_left (Real.log_le_log (by exact_mod_cast (show 0 < d by omega))
        (by exact_mod_cast (Nat.le_succ d))) _
    · simp
  have hc := harm_initial ha γ hγ
  have he' : (A:ℝ) * (4/(N:ℝ)) ≤ 4 / (A:ℝ) := by
    have hs : (A:ℝ) * A ≤ N := by exact_mod_cast Nat.sqrt_le N
    field_simp
    linarith
  have hi := split_sum ha (fun d => b d * harm (N/d))
  rw [reciprocal hN] at hi
  have hk := split_sum ha (fun d => b d * (Real.log N - Real.log d))
  have hga := abs_le.mp (le_refl |γ * gSum A|)
  change |G N - 1| ≤ 4 / (A:ℝ) + |γ * gSum A| + 20 * ε
  unfold G
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh, abs_le.mp hh', abs_le.mp hc, he',hi,hk,hga]

theorem G_tendsto : Tendsto G atTop (𝓝 1) := by
  obtain ⟨γ,hγ⟩ := harm_sub_log_asymp
  have hc : Tendsto (fun N : ℕ => 4 / (N.sqrt:ℝ) + |γ * gSum N.sqrt|)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => 4 / (N.sqrt:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_root)
    simpa using h0.add ((g_tendsto.comp tendsto_root).const_mul γ).abs
  rw [Metric.tendsto_atTop]
  intro ε he
  have hsmall := tendsto_gSum_mul_log.abs
  rw [abs_zero] at hsmall
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hsmall.eventually_le_const (show (0:ℝ) < ε/50 by positivity))
  have hall : ∀ᶠ N : ℕ in atTop, dist (G N) 1 < ε := by
    filter_upwards [tendsto_root.eventually_ge_atTop M, tendsto_root.eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_root)).eventually_ge_atTop 1,
      hc.eventually_le_const (show (0:ℝ) < ε/2 by positivity)] with N hN h2 hl hd
    rw [Real.dist_eq]
    have h := limit_cost h2 (show (0:ℝ) < ε/50 by positivity) hγ
      (fun _ h => hM _ (hN.trans h)) hl
    linarith only [h,hd,he]
  exact eventually_atTop.mp hall
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

/-- Möbius inversion separates off a summable local correction. -/

lemma convolve (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => Odd n), (μ n : ℝ) / n.totient * f n =
      ∑ k ∈ Icc 1 N, c k * (∑ d ∈ Icc 1 (N/k), b d * f (k*d)) := by
  have hm : (u * μ : ArithmeticFunction ℝ) = a := by
    rw [u, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
  calc
    _ = ∑ n ∈ Icc 1 N, (a n / n) * f n := by
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      rw [a_apply]
      have h : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      split_ifs
      · field_simp
      · simp
    _ = ∑ n ∈ Icc 1 N, ∑ k ∈ n.divisors, c k * (b (n/k) * f (k*(n/k))) := by
      refine sum_congr rfl fun n hn => ?_
      rw [← hm, mul_apply, Nat.sum_divisorsAntidiagonal (fun k d => u k *
        (μ : ArithmeticFunction ℝ) d),sum_div, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hkn := (Nat.mem_divisors.mp hk).1
      have hk0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_mem_divisors hk
      have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      rw [c,b,Nat.mul_div_cancel' hkn, Nat.cast_div hkn hk0.ne',intCoe_apply]
      field_simp
    _ = _ := by
      rw [hyperbola N (fun k d => c k * (b d * f (k*d)))]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

def z (N : ℕ) : ℝ := ∑ n ∈ (Icc 1 N).filter (fun n => Odd n), (μ n : ℝ) / n.totient

def Z (N : ℕ) : ℝ := ∑ n ∈ (Icc 1 N).filter (fun n => Odd n),
    (μ n : ℝ) / n.totient * (Real.log N - Real.log n)

def remLog (N k : ℕ) : ℝ := Real.log N - Real.log k - Real.log (N/k : ℕ)

lemma z_eq (N : ℕ) :
    z N * Real.log N = ∑' k : ℕ, c k * (gSum (N/k) * Real.log N) := by
  have h := convolve N (fun _ => 1)
  simp only [mul_one] at h
  unfold z
  rw [h, sum_mul, tsum_eq_sum (s := Icc 1 N)]
  · apply sum_congr rfl
    intro k _
    rw [mul_assoc]
    rfl
  intro k hk
  by_cases h : k=0
  · simp [h]
  · have hl : N < k := by simp only [mem_Icc] at hk; omega
    simp [Nat.div_eq_of_lt hl,gSum]

lemma Z_eq (N : ℕ) :
    Z N = ∑' k : ℕ, c k * (G (N/k) + gSum (N/k) * remLog N k) := by
  unfold Z
  rw [convolve N (fun n => Real.log N - Real.log n),tsum_eq_sum (s := Icc 1 N)]
  · refine sum_congr rfl fun k hk => ?_
    have hk0 : (0:ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
    unfold G
    change _ = c k * (_ + (∑ d ∈ Icc 1 (N/k), b d) * _)
    rw [sum_mul, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro d hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [Nat.cast_mul, Real.log_mul hk0.ne' hd0.ne', remLog]
    ring
  intro k hk
  by_cases h : k=0
  · simp [h]
  · have hl : N < k := by simp only [mem_Icc] at hk; omega
    simp [Nat.div_eq_of_lt hl,gSum,G]

lemma rem_bound {N k : ℕ} (hk : 1 ≤ k) (h : k ≤ N) : |remLog N k| ≤ 1 := by
  obtain ⟨h1,h2⟩ := quotient_log hk h
  rw [remLog, abs_of_nonneg h1]
  have hj : (1:ℝ) ≤ ((N/k:ℕ):ℝ) := by exact_mod_cast Nat.div_pos h hk
  exact h2.trans ((div_le_one (by linarith)).mpr hj)

lemma trem (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ => gSum (N/k) * remLog N k) atTop (𝓝 0) := by
  have ht := (g_tendsto.comp (Nat.tendsto_div_const_atTop (by omega : k ≠ 0))).norm
  rw [norm_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop k] with N hn
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (rem_bound hk hn)
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma z_kernel_limit {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ => gSum (N/k) * Real.log N) atTop (𝓝 0) := by
  have h := Nat.tendsto_div_const_atTop (by omega : k ≠ 0)
  have ht := ((tendsto_gSum_mul_log.comp h).add ((g_tendsto.comp h).mul_const (Real.log k))).add
    (trem k hk)
  simp only [Function.comp_def,zero_mul,add_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro N
  unfold remLog
  ring

lemma Z_limit : Tendsto Z atTop (𝓝 singular) := by
  obtain ⟨K,hK⟩ := G_tendsto.abs.bddAbove_range
  have hk (n : ℕ) : |G n| ≤ K := hK (Set.mem_range_self n)
  simp_rw [show Z = fun N => ∑' k : ℕ, c k * (G (N/k) + gSum (N/k) * remLog N k)
      from funext Z_eq]
  unfold singular
  refine tendsto_tsum_of_dominated_convergence (c_abs_summable.mul_right (K+2)) ?_ ?_
  · intro k
    rcases k.eq_zero_or_pos with h|h
    · simp [h]
    have ht := ((G_tendsto.comp (Nat.tendsto_div_const_atTop h.ne')).add
      (trem k h)).const_mul (c k)
    simpa using ht
  · refine Eventually.of_forall fun N k => ?_
    rw [Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add (hk _) ?_)
    by_cases h : k = 0
    · simp [h,gSum]
    rcases le_or_gt k N with hkN|hNk
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (rem_bound (by omega) hkN)).trans
        (abs_gSum_le_two _)
    · simp [Nat.div_eq_of_lt hNk,gSum]

lemma z_limit : Tendsto (fun N : ℕ => z N * Real.log N) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := tendsto_gSum_mul_log.abs.bddAbove_range
  have hk (n : ℕ) : |gSum n * Real.log n| ≤ K := hK (Set.mem_range_self n)
  have hp : 0 ≤ K := (abs_nonneg _).trans (hk 1)
  have hsum := (c_abs_summable.mul_right (K+2)).add (c_log_summable.mul_right 2)
  simp_rw [z_eq]
  have h0 : (0:ℝ) = ∑' _k : ℕ, (0:ℝ) := by simp
  nth_rw 1 [h0]
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro k
    rcases k.eq_zero_or_pos with h|h
    · simp [h]
    simpa using (z_kernel_limit h).const_mul (c k)
  · refine Eventually.of_forall fun N k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hlog := Real.log_natCast_nonneg k
    by_cases h : k = 0
    · simp [h]
    rcases le_or_gt k N with hkN|hNk
    · have hx : |gSum (N/k) * Real.log N| ≤ K + (2 + 2 * Real.log k) := by
        rw [show gSum (N/k) * Real.log N =
          gSum (N/k) * Real.log (N/k : ℕ) +
            (gSum (N/k) * remLog N k + gSum (N/k) * Real.log k) by unfold remLog; ring]
        refine (abs_add_le _ _).trans (add_le_add (hk _) ((abs_add_le _ _).trans
          (add_le_add ?_ ?_)))
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (rem_bound (by omega) hkN)).trans
            (abs_gSum_le_two _)
        · rw [abs_mul,abs_of_nonneg hlog]
          exact mul_le_mul_of_nonneg_right (abs_gSum_le_two _) hlog
      exact (mul_le_mul_of_nonneg_left hx (abs_nonneg (c k))).trans (le_of_eq (by ring))
    · simp only [Nat.div_eq_of_lt hNk, gSum, Icc_eq_empty_of_lt (show 0 < 1 by decide),
        sum_empty,zero_mul,abs_zero,mul_zero]
      positivity
end
end TwinMain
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

lemma cap_mono : Monotone cap :=
  fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)

lemma below_cap {t : ℝ} {d : ℕ} (hd : 0 < d) :
    d ≤ cap t ↔ Real.log d ≤ t := by
  rw [cap,Nat.le_floor_iff (Real.exp_pos _).le,Real.log_le_iff_le_exp (by positivity)]

lemma cap_top : Tendsto cap atTop atTop :=
  tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop

lemma cap_pos {t : ℝ} (ht : 0 ≤ t) : 1 ≤ cap t :=
  (below_cap one_pos).mpr (by simpa)

def basis (k : ℕ) (d : ℕ) (t : ℝ) :=
  if Real.log d ≤ t then (t-Real.log d)^k else 0

def smooth (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ d ∈ Icc 1 (cap t), a d * (t-Real.log d)^k

lemma smooth_sum {u v : ℝ} (hu : u ≤ v) (a : ℕ → ℝ) (k : ℕ) :
    smooth a k u = ∑ d ∈ Icc 1 (cap v), a d * basis k d u := by
  have hi : Icc 1 (cap u) = (Icc 1 (cap v)).filter fun d : ℕ => Real.log d ≤ u := by
    ext d
    simp only [mem_filter,mem_Icc]
    exact ⟨fun ⟨hd,h⟩ => ⟨⟨hd,h.trans (cap_mono hu)⟩,(below_cap hd).mp h⟩,
      fun ⟨⟨hd,_⟩,h⟩ => ⟨hd,(below_cap hd).mpr h⟩⟩
  simp only [smooth,hi,sum_filter,basis,mul_ite,mul_zero]

lemma smooth_zero (a : ℕ → ℝ) (k : ℕ) : smooth a (k+1) 0 = 0 := by
  simp [smooth,cap]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory
variable {a : ℕ → ℝ} {k j : ℕ} {c ε : ℝ}

lemma smooth_small {t T : ℝ} (ht : 0 ≤ t) (hu : t ≤ T) (a : ℕ → ℝ) (k : ℕ) :
    |smooth a k t| ≤ (∑ d ∈ Icc 1 (cap T), |a d|)* T^k := by
  have hT := ht.trans hu
  rw [smooth_sum hu,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold basis
  split
  next h =>
    exact (abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h) _)).le.trans
      (pow_le_pow_left₀ (sub_nonneg.mpr h) ((sub_le_self _ (Real.log_natCast_nonneg _)).trans hu) _)
  · simp [pow_nonneg hT k]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular Z z)
open MeasureTheory

def shifted (r d : ℕ) : ℝ :=
  if Odd d ∧ r.Coprime d then (μ d:ℝ) / d.totient else 0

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

lemma smooth_one (t : ℝ) :
    smooth (shifted 1) 1 t = Z (cap t) + z (cap t) * (t - Real.log (cap t)) := by
  rw [smooth,TwinMain.Z,TwinMain.z,sum_mul,← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases h : Odd d <;> simp [shifted,h]
  ring

lemma smooth_one_limit : Tendsto (smooth (shifted 1) 1) atTop (𝓝 singular) := by
  have hz := (TwinMain.z_limit.comp cap_top).norm
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_zero] at hz
  have h : Tendsto (fun t => z (cap t) * (t-Real.log (cap t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop 0,
      (log_nat.comp cap_top).eventually_ge_atTop 1] with t ht hl
    obtain ⟨ha,hb⟩ := cap_log ht
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg ha,
      abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb.trans hl) (abs_nonneg _)
  simpa only [Function.comp_apply,add_zero,← smooth_one] using
    (TwinMain.Z_limit.comp cap_top).add h
end
end TwinSelberg
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def valid (r : ℕ) : Prop := Odd r ∧ Squarefree r
instance (r : ℕ) : Decidable (valid r) := Classical.propDecidable _

lemma valid.pos {r : ℕ} (hr : valid r) : 0 < r := hr.1.pos

lemma valid.factor {d r : ℕ} (hr : valid r) (hd : d ∣ r) : valid d :=
  ⟨hr.1.of_dvd_nat hd,hr.2.squarefree_of_dvd hd⟩

def den (r : ℕ) := ∏ p ∈ r.primeFactors, ((p:ℝ)-2)

lemma den_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    den (a*b) = den a * den b := by
  unfold den
  rw [Nat.primeFactors_mul ha.ne' hb.ne',prod_union hc.disjoint_primeFactors]

lemma den_prime {p : ℕ} (hp : p.Prime) : den p = (p:ℝ)-2 := by
  simp [den,hp.primeFactors]

def diagonal (r : ℕ) : ℝ := if valid r then 1 / den r else 0

lemma valid_mul {x y : ℕ} (hp : x.Coprime y) :
    valid (x*y) ↔ valid x ∧ valid y := by
  rw [valid,valid,valid,Nat.odd_mul,Nat.squarefree_mul hp]
  tauto

lemma diagonal_one : diagonal 1 = 1 := by simp [diagonal,valid,den]

lemma diagonal_mul {x y : ℕ} (hc : x.Coprime y) :
    diagonal (x*y) = diagonal x * diagonal y := by
  simp only [diagonal,valid_mul hc]
  by_cases hx : valid x
  · by_cases hy : valid y
    · simp [hx,hy,den_mul hx.pos hy.pos hc,mul_comm]
    simp [hy]
  simp [hx]

def W : ArithmeticFunction ℝ := ⟨fun r => r * diagonal r, by simp⟩

def V : ArithmeticFunction ℝ := W * (μ : ArithmeticFunction ℝ)

def corr (d : ℕ) : ℝ := V d / d

lemma W_apply (r : ℕ) : W r = (r:ℝ) * diagonal r := rfl

lemma W_mult : W.IsMultiplicative := by
  constructor
  · simp [W_apply,diagonal_one]
  intro x y hc
  rw [W_apply,W_apply,W_apply,diagonal_mul hc,Nat.cast_mul]
  ring

lemma V_mult : V.IsMultiplicative := W_mult.mul isMultiplicative_moebius.intCast

lemma corr_mul {x y : ℕ} (hc : x.Coprime y) :
    corr (x*y) = corr x * corr y := by
  rw [corr,corr,corr,V_mult.map_mul_of_coprime hc,Nat.cast_mul]
  ring

@[simp] lemma corr_one : corr 1 = 1 := by simp [corr,V_mult.map_one]

@[simp] lemma corr_zero : corr 0 = 0 := by simp [corr]

lemma V_sum : V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = W := by
  rw [V,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

lemma V_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    V (p^(i+1)) = W (p^(i+1)) - W (p^i) := by
  rw [← V_sum,coe_mul_zeta_apply,coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp,sum_range_succ,add_sub_cancel_left]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

lemma W_square {p : ℕ} (hp : p.Prime) (j : ℕ) :
    W (p^(j+2)) = 0 := by
  have h : ¬valid (p^(j+2)) := by
    intro hh
    have hm := moebius_ne_zero_iff_squarefree.mpr hh.2
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)] at hm
    exact hm rfl
  simp [W_apply,diagonal,h]

lemma W_one : W 1 = 1 := W_mult.map_one

lemma corr_prime {p : ℕ} (hp : p.Prime) :
    corr p = diagonal p - 1 / p := by
  have h := V_pow hp 0
  simp only [Nat.zero_add,pow_zero,pow_one,W_one] at h
  have h0 := hp.pos
  rw [corr,h,W_apply]
  field_simp

lemma corr_square {p : ℕ} (hp : p.Prime) :
    corr (p^2) = -(diagonal p / p) := by
  have h := V_pow hp 1
  rw [W_square hp 0,pow_one,zero_sub] at h
  have h0 := hp.pos
  rw [corr,h,W_apply,Nat.cast_pow]
  field_simp

lemma corr_later {p j : ℕ} (hp : p.Prime) (hj : j ∉ range 3) :
    corr (p^j) = 0 := by
  have h := not_lt.mp (mt mem_range.mpr hj)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [show j = k+2+1 by omega, corr,V_pow hp (k+2),W_square hp (k+1),W_square hp k,
    sub_zero,zero_div]

lemma corr_abs_sum {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => |corr (p^j)|) (1 + |diagonal p - 1/p| + |diagonal p / p|) := by
  have h : HasSum (fun j : ℕ => |corr (p^j)|) (∑ j ∈ range 3, |corr (p^j)|) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by simp [corr_later hp hj]
  simpa only [sum_range_succ, sum_range_zero,zero_add,pow_zero,pow_one,corr_one,abs_one,
    corr_prime hp,corr_square hp,abs_neg] using h

lemma diagonal_prime {p : ℕ} (hp : p.Prime) (hh : p ≠ 2) :
    diagonal p = 1/((p:ℝ)-2) := by
  rw [diagonal, if_pos (show valid p from ⟨hp.odd_of_ne_two hh,hp.squarefree⟩),
    den_prime hp]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

lemma corr_bound {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, |corr (p^j)|) ≤ Real.exp (9 * (1 / (p:ℝ)^2)) := by
  rw [(corr_abs_sum hp).tsum_eq]
  refine le_trans ?_ (Real.add_one_le_exp _)
  by_cases he : p = 2
  · subst p
    norm_num [diagonal,valid]
  have ph : 3 ≤ p := by have := hp.two_le; omega
  have h : (3:ℝ) ≤ p := by exact_mod_cast ph
  have h1 : 0 < (p:ℝ)-2 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  rw [diagonal_prime hp he,abs_of_nonneg (sub_nonneg.mpr
    (one_div_le_one_div_of_le h1 (by linarith))),abs_of_nonneg (by positivity)]
  field_simp
  nlinarith

lemma corr_summable : Summable (fun d => |corr d|) := by
  let B := fun n : ℕ => 9 * (1 / (n:ℝ)^2)
  have hB : Summable B := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 9
  have hB0 : ∀ n, 0 ≤ B n := fun _ => by unfold B; positivity
  refine summable_of_sum_range_le (c := Real.exp (∑' n, B n)) (fun _ => abs_nonneg _) ?_
  intro N
  have hf : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖|corr (p^j)|‖) :=
    fun hp => (corr_abs_sum hp).summable.norm
  have hu : ∀ {a b : ℕ}, a.Coprime b → |corr (a*b)| = |corr a| * |corr b| :=
    fun h => by rw [corr_mul h,abs_mul]
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=fun d => |corr d|) (by simp) hu hf N).2
  have hi : HasSum (N.smoothNumbers.indicator (fun d => |corr d|))
      (∏ p ∈ N.primesBelow, ∑' j : ℕ, |corr (p^j)|) :=
    hasSum_subtype_iff_indicator.mp hs
  calc
    _ = ∑ n ∈ range N, N.smoothNumbers.indicator (fun d => |corr d|) n := by
      apply sum_congr rfl
      intro n hn
      rcases n.eq_zero_or_pos with h|h
      · simp [h,Set.indicator]
      rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt h (mem_range.mp hn))]
    _ ≤ ∑' n, N.smoothNumbers.indicator (fun d => |corr d|) n := by
      refine hi.summable.sum_le_tsum _ fun n _ => ?_
      by_cases hn : n ∈ N.smoothNumbers <;> simp [hn]
    _ = _ := hi.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (B p) :=
      prod_le_prod (fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
        fun _ hp => corr_bound (Nat.mem_primesBelow.mp hp).2
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      exact hB.sum_le_tsum _ fun _ _ => hB0 _
end
end TwinSelberg
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

lemma cap_mul {d : ℕ} (hd : 0 < d) (t : ℝ) :
    cap (t-Real.log d) = cap t / d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  apply eq_of_forall_le_iff
  intro m
  rw [Nat.le_div_iff_mul_le hd,cap,cap,Nat.le_floor_iff (Real.exp_pos _).le,
    Nat.le_floor_iff (Real.exp_pos _).le,Real.exp_sub,Real.exp_log hd',le_div_iff₀ hd',
    Nat.cast_mul]

lemma cap_before {t : ℝ} (h : t < 0) : cap t = 0 := by
  by_contra! hn
  have h1 := (below_cap (d:=1) one_pos).mp (show 1 ≤ cap t by omega)
  simp only [Nat.cast_one,Real.log_one] at h1
  linarith

lemma smooth_before {t : ℝ} (h : t ≤ 0) (a : ℕ → ℝ) (k : ℕ) :
    smooth a (k+1) t = 0 := by
  rcases h.eq_or_lt with h|h
  · rw [h,smooth_zero]
  simp [smooth,cap_before h]
end
end TwinSelberg
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def pick (r d : ℕ) (v : ℝ) := if r ∣ d then v else 0
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def support (L : ℝ) := (Icc 1 (cap L)).filter valid

lemma mem_support {L : ℝ} {a : ℕ} :
    a ∈ support L ↔ valid a ∧ a ≤ cap L := by
  simp only [support,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

def reduced (k : ℕ) (L : ℝ) (a : ℕ) := shifted 1 a * (L-Real.log a)^(k+1)

lemma reduced_valid {k : ℕ} {L : ℝ} {a : ℕ} (h : reduced k L a ≠ 0) : valid a := by
  by_cases ho : Odd a
  · refine ⟨ho,?_⟩
    by_contra hs
    simp [reduced,shifted,moebius_eq_zero_of_not_squarefree hs] at h
  simp [reduced,shifted,ho] at h
end
end TwinSelberg
end

section
namespace TwinTwist
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma sf_induction {P : ℕ → Prop} (h1 : P 1)
    (step : ∀ p r : ℕ, p.Prime → p.Coprime r → Squarefree r → P r → P (p*r))
    {r : ℕ} (hr : Squarefree r) : P r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r = 1
    · rwa [h]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨m,rfl⟩ := hd
    have hsm := hr.squarefree_of_dvd (dvd_mul_left m p)
    have hm0 : 0 < m := Nat.pos_of_ne_zero hsm.ne_zero
    have hlt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
    exact step p m hp (Nat.coprime_of_squarefree_mul hr) hsm (ih m hlt hsm)
end
end TwinTwist
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinUpper

lemma phi_pos {a : ℕ} (ha : 0 < a) : (0:ℝ) < a.totient := by
  exact_mod_cast Nat.totient_pos.mpr ha

lemma weight_phi {a : ℕ} (ha : 0 < a) : weightW a = a / (a.totient:ℝ) := by
  have hp : 0 < (∏ q ∈ a.primeFactors, ((q:ℝ)-1)) :=
    prod_pos fun q hq => sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt)
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors a)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  have hsub : (∏ q ∈ a.primeFactors, ((q-1:ℕ):ℝ)) =
      ∏ q ∈ a.primeFactors, ((q:ℝ)-1) := by
    apply prod_congr rfl
    intro q hq
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_lt.le, Nat.cast_one]
  rw [hsub] at h
  rw [weightW,prod_div_distrib,div_eq_div_iff hp.ne' (phi_pos ha).ne',mul_comm]
  exact h

lemma sub_dvd {P a d : ℕ} (hp : P ≠ 0) (ha : a ∣ P) (hd : d ∣ P) :
    d ∣ a ↔ P/a ∣ P/d := by
  rw [Nat.dvd_div_iff_mul_dvd hd,mul_comm d]
  have hv : P/a ∣ P := Nat.div_dvd_of_dvd ha
  rw [← Nat.dvd_div_iff_mul_dvd hv,Nat.div_div_self ha hp]

theorem divisor_mass {P d : ℕ} (hs : Squarefree P) (hd : d ∣ P) :
    (∑ a ∈ P.divisors with d ∣ a, 1 / (a.totient:ℝ)) = weightW P / d := by
  have hp : 0 < P := Nat.pos_of_ne_zero hs.ne_zero
  have hd0 := Nat.pos_of_dvd_of_pos hd hp
  have hb : 0 < P/d := Nat.div_pos (Nat.le_of_dvd hp hd) hd0
  have hsum : (∑ a ∈ P.divisors with d ∣ a, 1 / (a.totient:ℝ)) =
      ∑ b ∈ (P/d).divisors, (b.totient:ℝ) / P.totient := by
    refine sum_bij' (fun a _ => P/a) (fun b _ => P/b) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha,hd'⟩ := mem_filter.mp ha
      exact Nat.mem_divisors.mpr ⟨(sub_dvd hp.ne' (Nat.mem_divisors.mp ha).1 hd).mp hd',hb.ne'⟩
    · intro b h
      have hh := (Nat.mem_divisors.mp h).1
      have hv : b ∣ P := dvd_trans hh (Nat.div_dvd_of_dvd hd)
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,hp.ne'⟩,?_⟩
      rw [Nat.dvd_div_iff_mul_dvd hv,mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hd).mp hh
    · intro a ha
      exact Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp ha).1).1 hp.ne'
    · intro b hb'
      exact Nat.div_div_self (dvd_trans (Nat.mem_divisors.mp hb').1
        (Nat.div_dvd_of_dvd hd)) hp.ne'
    · intro a ha
      have h := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
      have hc : a.Coprime (P/a) := Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' h])
      have ht := Nat.totient_mul hc
      rw [Nat.mul_div_cancel' h] at ht
      rw [div_eq_div_iff (phi_pos (Nat.pos_of_dvd_of_pos h hp)).ne' (phi_pos hp).ne',
        one_mul,ht,Nat.cast_mul,mul_comm]
  rw [hsum,← sum_div,← Nat.cast_sum,Nat.sum_totient,weight_phi hp]
  have h : (P/d:ℕ) * (d:ℝ) = (P:ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
  have h1 : (0:ℝ) < d := by exact_mod_cast hd0
  have h2 := phi_pos hp
  field_simp
  exact h

theorem all_mass {P : ℕ} (hs : Squarefree P) :
    (∑ a ∈ P.divisors, 1/(a.totient:ℝ)) = weightW P := by
  simpa using divisor_mass hs (one_dvd P)
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma sf_dvd {a b : ℕ} (hs : Squarefree a) (hb : b ≠ 0) :
    a ∣ b ↔ a.primeFactors ⊆ b.primeFactors := by
  convert Nat.prod_primeFactors_dvd_iff (n:=a) hb using 2
  exact (Nat.prod_primeFactors_of_squarefree hs).symm
end
end TwinCenter
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

/-- On side false the prime is n, on side true it is n+2. -/

def offset (b : Bool) : ℕ := if b then 2 else 0

lemma offset_le (b : Bool) : offset b ≤ 2 := by cases b <;> decide

def theta (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def residue (b : Bool) (q : ℕ) : ℕ :=
  if Odd q then (if b then 2 else q-2) else 1

lemma residue_cop (b : Bool) (q : ℕ) : (residue b q).Coprime q := by
  by_cases ho : Odd q
  · cases b
    · simp only [residue,ho,if_true,Bool.false_eq_true,if_false]
      rcases Nat.lt_or_ge q 2 with h|h
      · have : q=1 := by have := ho.pos;omega
        rw [this]
        exact Nat.coprime_one_right _
      exact (Nat.coprime_self_sub_left h).2 (Nat.coprime_two_left.2 ho)
    simp [residue,ho]
  simp [residue,ho]

lemma residue_dvd {q : ℕ} (ho : Odd q) (b : Bool) (n : ℕ) :
    (n+offset b)%q = (residue b q)%q ↔ q ∣ n+offset (!b) := by
  cases b
  · simpa [offset,residue,ho] using M511.res ho n
  simp only [offset,residue,ho,if_true,Bool.not_true,Bool.false_eq_true,if_false,add_zero]
  change Nat.ModEq q (n+2) 2 ↔ q ∣ n
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' 2 (by simpa using h),fun h => by
    simpa using h.add_right 2⟩

def prefixSum (b : Bool) (q t : ℕ) := ∑ p ∈ (range (t+1)).filter
  (fun p => p.Prime ∧ p%q = (residue b q)%q), Real.log p
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def scale (r : ℝ) (x : ℕ) := r * Real.log x

lemma scale_top {r : ℝ} (hr : 0 < r) : Tendsto (scale r) atTop atTop :=
  log_nat.const_mul_atTop hr
end
end TwinSelberg
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open HLTypeIbTail
open scoped ArithmeticFunction.zeta

lemma divisor_mobius (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d:ℝ)) = if n=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) coe_zeta_mul_moebius
  change ((↑ζ * μ : ArithmeticFunction ℤ) n) = _ at h
  rw [coe_zeta_mul_apply] at h
  simpa [one_apply] using congrArg (Int.cast : ℤ → ℝ) h

lemma supported_identity {g : ℕ} (hg : 0 < g) (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, (μ (g*d):ℝ)) =
      if m ∈ Nat.factoredNumbers g.primeFactors then (μ g:ℝ) else 0 := by
  let s := m.primeFactors \ g.primeFactors
  let r := ∏ p ∈ s,p
  have hs : ∀ p ∈ s,Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have hr : r.primeFactors = s := Nat.primeFactors_prod hs
  have hr0 : 0 < r := prod_pos (fun p h => (hs p h).pos)
  have hc : g.Coprime r := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    refine Nat.Coprime.symm ((hs p hp).coprime_iff_not_dvd.mpr ?_)
    exact fun h => (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hs p hp,h,hg.ne'⟩)
  have hd : r ∣ m := (prod_dvd_prod_of_subset _ _ (fun p => p)
    (sdiff_subset (s:=m.primeFactors) (t:=g.primeFactors))).trans (Nat.prod_primeFactors_dvd m)
  have he : (∑ d ∈ m.divisors, (μ (g*d):ℝ)) = (μ g:ℝ) * ∑ d ∈ r.divisors, (μ d:ℝ) := by
    rw [mul_sum]
    refine (sum_subset (s₁:=r.divisors) (s₂:=m.divisors)
      (f:=fun d => (μ (g*d):ℝ)) ?_ ?_).symm.trans ?_
    · intro d h
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans hd,hm.ne'⟩
    · intro d h hn
      have hu : ¬Squarefree (g*d) := by
        intro ht
        refine hn (Nat.mem_divisors.mpr ⟨(sf_dvd ht.of_mul_right hr0.ne').mpr ?_,hr0.ne'⟩)
        rw [hr]
        intro p hp
        exact mem_sdiff.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp h).1 hm.ne' hp,
          fun h' => disjoint_left.mp (Nat.coprime_of_squarefree_mul ht).disjoint_primeFactors h' hp⟩
      rw [moebius_eq_zero_of_not_squarefree hu,Int.cast_zero]
    · refine sum_congr rfl fun d h => ?_
      rw [isMultiplicative_moebius.map_mul_of_coprime (hc.of_dvd_right (Nat.mem_divisors.mp h).1),
        Int.cast_mul]
  rw [he,divisor_mobius]
  have hh : r=1 ↔ m ∈ Nat.factoredNumbers g.primeFactors := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset,and_iff_right hm.ne',
      ← sdiff_eq_empty_iff_subset]
    constructor
    · intro h
      change s = ∅
      rw [← hr,h,Nat.primeFactors_one]
    · intro h
      change s=∅ at h
      simp [r,h]
  simp only [hh]
  split <;> simp

def components (g t : ℕ) := (Icc 1 t).filter (· ∈ Nat.factoredNumbers g.primeFactors)
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinUpper HLTypeIbTail

def inverseNat : ℕ →* ℝ where
  toFun := fun d => 1/(d:ℝ)
  map_one' := by simp
  map_mul' := by intro x y; simp [mul_comm]

theorem component_mass (g t : ℕ) :
    (∑ h ∈ components g t, 1/(h:ℝ)) ≤ weightW g := by
  have h : ∀ {p : ℕ}, p.Prime → ‖inverseNat p‖ < 1 := by
    intro p hp
    change ‖1/(p:ℝ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p),
        one_mul]
    exact_mod_cast hp.one_lt
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=inverseNat) h g.primeFactors).2
  let A := (components g t).attach
  let e : (components g t) ↪ Nat.factoredNumbers g.primeFactors :=
    ⟨fun q => ⟨q.val,(mem_filter.mp q.property).2⟩, by
      intro a b heq; exact Subtype.ext (congrArg (fun z : Nat.factoredNumbers g.primeFactors => z.val) heq)⟩
  have ha := hs.summable.sum_le_tsum (A.map e)
    (fun n _ => (by change (0:ℝ) ≤ 1/(n.val:ℝ); positivity))
  rw [hs.tsum_eq, sum_map, filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)] at ha
  have hprod : (∏ p ∈ g.primeFactors, (1 - inverseNat p)⁻¹) = weightW g := by
    refine prod_congr rfl fun p hp => ?_
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    change (1 - 1/(p:ℝ))⁻¹ = _
    have : (0:ℝ) < p := by linarith
    rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp,inv_div]
  rw [hprod] at ha
  rw [← sum_attach]
  exact ha
end
end TwinCenter
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def unit (x : ℕ) : ℝ := (Real.log x) ^ ((400:ℝ)⁻¹)

lemma unit_top : Tendsto unit atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(400:ℝ)⁻¹)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma unit_pow (x : ℕ) : (unit x)^400 = Real.log x := by
  simpa [unit] using Real.rpow_inv_natCast_pow (n:=400) (Real.log_natCast_nonneg x) (by decide)

lemma pow_step {n : ℝ} (hn : 100 ≤ n) {i j : ℕ} (h : i < j) :
    100*n^i ≤ n^j := by
  have hn' : 0 < n := by linarith
  calc
    _ ≤ n*n^i := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = n^(i+1) := by rw [pow_succ']
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h
end
end TwinCenter
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {x Y R Z : ℕ} {n : ℝ}

lemma beat_power (r : ℕ) (C : ℝ) :
    ∀ᶠ n : ℝ in atTop, C * n^r ≤ Real.exp (n/20) := by
  have ht : Tendsto (fun n : ℝ => Real.exp (n/20) / (n/20)^r) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop r).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<20))
  filter_upwards [ht.eventually_ge_atTop (C*20^r),eventually_gt_atTop (0:ℝ)] with n hn hp
  have hu := (le_div_iff₀ (by positivity : (0:ℝ)<(n/20)^r)).mp hn
  rw [mul_assoc,← mul_pow,show 20*(n/20)=n by ring] at hu
  exact hu
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_3x {x : ℕ} (hx : 0 < x) :
    Real.log (3*x:ℕ) ≤ Real.log x + 2 := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
end
end TwinCenter
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def cut (m : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d:ℝ) * max (t-Real.log d) 0
end
end TwinCenter
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap cap_top cap_log smooth smooth_small smooth_before)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

def basic (t : ℝ) := smooth TwinMain.b 1 t

lemma basic_exact (t : ℝ) :
    basic t = TwinMain.G (cap t) + HLTypeIbTail.gSum (cap t)*(t-Real.log (cap t)) := by
  rw [basic,smooth,TwinMain.G,HLTypeIbTail.gSum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [TwinMain.b,pow_one]
  ring

theorem basic_limit : Tendsto basic atTop (𝓝 1) := by
  have h : Tendsto (fun t => HLTypeIbTail.gSum (cap t)*(t-Real.log (cap t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (TwinMain.g_tendsto.comp cap_top).norm :
      Tendsto (fun t => ‖HLTypeIbTail.gSum (cap t)‖) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [norm_mul,Real.norm_eq_abs (t-Real.log (cap t)),abs_of_nonneg (cap_log ht).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (cap_log ht).2
  change Tendsto (fun t => basic t) atTop (𝓝 1)
  simpa only [basic_exact,Function.comp_apply,add_zero] using
    ((TwinMain.G_tendsto.comp cap_top).add h : Tendsto
      (fun t => TwinMain.G (cap t) + HLTypeIbTail.gSum (cap t)*(t-Real.log (cap t)))
        atTop (𝓝 (1+0)))

lemma basic_small (ht : t ≤ 0) : basic t = 0 := smooth_before ht _ 0

theorem basic_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |basic t| ≤ C := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp basic_limit 1 one_pos)
  let U := max 0 T
  let B := (∑ d ∈ Icc 1 (cap U), |TwinMain.b d|) * U ^ 1
  refine ⟨max 2 B,le_trans (by norm_num) (le_max_left _ _),fun t => ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [basic_small ht,abs_zero];exact le_trans (by norm_num) (le_max_left _ _)
  rcases le_or_gt T t with hu | hu
  · have h := hT t hu
    rw [Real.dist_eq,abs_lt] at h
    exact le_trans (abs_le.mpr ⟨by linarith,by linarith⟩) (le_max_left _ _)
  exact (smooth_small ht.le (hu.le.trans (le_max_right _ _)) TwinMain.b 1).trans
    (le_max_right _ _)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap cap_mul smooth)
open TwinUpper (weightW)
open TwinCenter (components inverseNat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

/-- The logarithmic Möbius sum with a fixed factor g left in the coefficient. -/

def sectionSum (g : ℕ) (t : ℝ) :=
  ∑ r ∈ Icc 1 (cap t), (μ (g*r):ℝ)/r * (t-Real.log r)

theorem section_expand (hg : 0 < g) (t : ℝ) :
    sectionSum g t =
      (μ g:ℝ) * ∑ h ∈ components g (cap t), basic (t-Real.log h)/h := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f:=fun r => (μ (g*r):ℝ))
    (g:=fun m => if m ∈ Nat.factoredNumbers g.primeFactors then (μ g:ℝ) else 0)).mp
    (TwinCenter.supported_identity hg)
  let F := fun d r : ℕ => if d ∈ Nat.factoredNumbers g.primeFactors then
      (μ g:ℝ)*((μ r:ℝ) / r * (t-Real.log d-Real.log r) / d) else 0
  have he : sectionSum g t = ∑ m ∈ Icc 1 (cap t), ∑ d ∈ m.divisors, F d (m/d) := by
    refine sum_congr rfl fun m hm => ?_
    rw [← h m (mem_Icc.mp hm).1, Nat.sum_divisorsAntidiagonal' (fun r d =>
      (μ r:ℝ) * (if d ∈ Nat.factoredNumbers g.primeFactors then (μ g:ℝ) else 0)),
      sum_div,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hm0 := (mem_Icc.mp hm).1
    have hd0 := Nat.pos_of_mem_divisors hd
    have hq0 := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.mem_divisors.mp hd).1) hd0
    have hid : ((m/d:ℕ):ℝ) * d = m := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
    have hl : Real.log m = Real.log (m/d:ℕ) + Real.log d := by
      rw [← Real.log_mul (by positivity) (by positivity),hid]
    unfold F
    split
    · rw [hl,← hid]
      ring
    · ring
  rw [he,TwinMain.hyperbola,components,sum_filter,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases hh : d ∈ Nat.factoredNumbers g.primeFactors
  · simp only [F,if_pos hh,basic,smooth,cap_mul (mem_Icc.mp hd).1,
      TwinMain.b,pow_one,Finset.sum_div,mul_sum]
  · simp [F,hh]

lemma component_series (g : ℕ) :
    HasSum (fun d : Nat.factoredNumbers g.primeFactors => 1/(d.val:ℝ)) (weightW g) := by
  have h : ∀ {p : ℕ}, p.Prime → ‖inverseNat p‖ < 1 := by
    intro p hp
    change ‖1/(p:ℝ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p),
        one_mul]
    exact_mod_cast hp.one_lt
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=inverseNat) h g.primeFactors).2
  rw [filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)] at hs
  have hprod : (∏ p ∈ g.primeFactors, (1 - inverseNat p)⁻¹) = weightW g := by
    refine prod_congr rfl fun p hp => ?_
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    change (1 - 1/(p:ℝ))⁻¹ = _
    have : (0:ℝ) < p := by linarith
    rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp,inv_div]
  rw [hprod] at hs
  exact hs
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap below_cap)
open TwinUpper (weightW)
open TwinCenter (components component_mass)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

def restricted (g : ℕ) : ℕ → ℝ :=
  (Nat.factoredNumbers g.primeFactors).indicator (fun d : ℕ => 1/(d:ℝ))

lemma restricted_series (g : ℕ) : HasSum (restricted g) (weightW g) :=
  hasSum_subtype_iff_indicator.mp (component_series g)

lemma shifted_top (y : ℝ) : Tendsto (fun t => t-y) atTop atTop := by
  simp_rw [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ tendsto_id

lemma section_tsum (hg : 0 < g) (t : ℝ) :
    sectionSum g t = (μ g:ℝ) * ∑' d : ℕ, restricted g d * basic (t-Real.log d) := by
  rw [section_expand hg,tsum_eq_sum (s:=components g (cap t))]
  · congr 1
    refine sum_congr rfl fun d hd => ?_
    rw [restricted,Set.indicator_of_mem (mem_filter.mp hd).2]
    ring
  intro d hd
  by_cases h : d ∈ Nat.factoredNumbers g.primeFactors
  · have h0 := Nat.pos_of_ne_zero (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp h).1
    have hu : cap t < d := lt_of_not_ge fun he => hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,he⟩,h⟩)
    have hl : t < Real.log d := lt_of_not_ge (fun he => hu.not_ge ((below_cap h0).mpr he))
    rw [basic_small (sub_nonpos.mpr hl.le),mul_zero]
  rw [restricted,Set.indicator_of_notMem h,zero_mul]

lemma restricted_nn (g d : ℕ) : 0 ≤ restricted g d := by
  unfold restricted
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem section_limit (hg : 0 < g) :
    Tendsto (sectionSum g) atTop (𝓝 ((μ g:ℝ) * weightW g)) := by
  obtain ⟨C,hc,h⟩ := basic_bound
  have hs := restricted_series g
  have hu : Tendsto (fun t => ∑' d : ℕ, restricted g d * basic (t-Real.log d))
      atTop (𝓝 (weightW g)) := by
    rw [← hs.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (hs.summable.mul_right C) ?_ ?_
    · intro d
      simpa using (basic_limit.comp (shifted_top (Real.log d))).const_mul (restricted g d)
    exact Eventually.of_forall fun t d => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (restricted_nn _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (restricted_nn _ _)
  exact (hu.const_mul (μ g:ℝ)).congr (fun t => (section_tsum hg t).symm)

theorem section_bound {C : ℝ} (h : ∀ t, |basic t| ≤ C) (hg : 0 < g) (t : ℝ) :
    |sectionSum g t| ≤ C * weightW g := by
  have hc := (abs_nonneg _).trans (h 1)
  rw [section_expand hg,abs_mul]
  have hμ : |(μ g:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=g))
  refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (component_mass g (cap t)) hc)
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),mul_one_div]
  exact div_le_div_of_nonneg_right (h _) (by positivity)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap cap_mul support pick)
open TwinUpper (weightW)
open TwinCenter (weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

def logW (t : ℝ) (d : ℕ) : ℝ := (μ d:ℝ)*(t-Real.log d)

def row (t : ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ support t, pick r d (logW t d / d)

lemma twice_valid (hd : valid d) : μ (2*d) = -μ d := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_two_left.mpr hd.1),
    moebius_apply_prime Nat.prime_two,neg_one_mul]

lemma twice_invalid (hd : ¬valid d) : μ (2*d) = 0 := by
  refine moebius_eq_zero_of_not_squarefree fun hs => ?_
  exact hd ⟨Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hs),hs.of_mul_right⟩

lemma row_as_sum (t : ℝ) (r : ℕ) :
    row t r =
      ∑ d ∈ Icc 1 (cap t) with r ∣ d, -(μ (2*d):ℝ)/d * (t-Real.log d) := by
  rw [row,support,sum_filter,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : valid d
  · by_cases hr : r ∣ d <;> simp [pick,h,hr,twice_valid h,logW]
    ring
  simp [h,twice_invalid h]

theorem row_formula (hr : 0 < r) (t : ℝ) :
    row t r = -sectionSum (2*r) (t-Real.log r)/r := by
  rw [row_as_sum,sectionSum,cap_mul hr,← sum_neg_distrib,sum_div]
  refine sum_bij' (fun d _ => d/r) (fun e _ => r*e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    obtain ⟨hl,hh⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl h) hr,Nat.div_le_div_right hh⟩
  · intro e he
    obtain ⟨hl,hu⟩ := mem_Icc.mp he
    rw [Nat.le_div_iff_mul_le hr,mul_comm] at hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hl,hu⟩,dvd_mul_right _ _⟩
  · intro d hd;exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro d hd;exact Nat.mul_div_cancel_left d hr
  intro d hd
  obtain ⟨h,hd⟩ := mem_filter.mp hd
  have hd0 := (mem_Icc.mp h).1
  have he0 := Nat.div_pos (Nat.le_of_dvd hd0 hd) hr
  have hm : (r:ℝ)*((d/r:ℕ):ℝ) = d := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have hl : Real.log d = Real.log r + Real.log (d/r:ℕ) := by
    rw [← Real.log_mul (by positivity) (by positivity),hm]
  rw [hl,mul_assoc 2 r,Nat.mul_div_cancel' hd,← hm]
  ring

theorem row_limit (hr : valid r) :
    Tendsto (fun t => row t r) atTop (𝓝 (2*(μ r:ℝ)/r.totient)) := by
  have h0 := hr.pos
  have hi : 0 < 2*r := by omega
  have h := ((section_limit hi).comp (shifted_top (Real.log r))).neg.div_const (r:ℝ)
  have he : -((μ (2*r):ℝ) * weightW (2*r))/r = 2*(μ r:ℝ)/r.totient := by
    rw [weight_phi hi,twice_valid hr,Nat.totient_mul (Nat.coprime_two_left.mpr hr.1),
      Nat.totient_two,one_mul]
    push_cast
    have := phi_pos h0
    field_simp
  simp_rw [row_formula h0]
  rw [he] at h
  exact h

theorem row_bound {C : ℝ} (h : ∀ t, |basic t| ≤ C) (hr : valid r) (t : ℝ) :
    |row t r| ≤ 2*C/r.totient := by
  have h0 := hr.pos
  have hi : 0 < 2*r := by omega
  rw [row_formula h0,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r)]
  refine (div_le_div_of_nonneg_right (section_bound h hi _) (by positivity)).trans_eq ?_
  rw [weight_phi hi,Nat.totient_mul (Nat.coprime_two_left.mpr hr.1),Nat.totient_two,one_mul]
  push_cast
  have := phi_pos h0
  field_simp
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid mem_support pick)
open TwinCenter (phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (corr corr_mul corr_prime diagonal_prime)
open TwinTwist (sf_induction)

lemma local_corr {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    1 / (p.totient:ℝ)^2 ≤ |corr p| := by
  have h2 : 2 < p := lt_of_le_of_ne hp.two_le (by
    rintro rfl
    exact (by decide : ¬ Odd 2) ho)
  have hp2 : (2:ℝ) < p := by exact_mod_cast h2
  refine le_trans ?_ (le_abs_self _)
  rw [corr_prime hp,diagonal_prime hp (ne_of_gt h2),Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hu : (0:ℝ) < p := by linarith
  have hs : (0:ℝ) < (p:ℝ)-1 := by linarith
  have hv : (0:ℝ) < (p:ℝ)-2 := by linarith
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-1)]

lemma phi_corr (hr : valid r) : 1/(r.totient:ℝ)^2 ≤ |corr r| := by
  refine sf_induction (P:=fun d => Odd d → 1/(d.totient:ℝ)^2 ≤ |corr d|) ?_ ?_ hr.2 hr.1
  · simp
  intro p r hp hc _ ih h
  obtain ⟨ho,hu⟩ := Nat.odd_mul.mp h
  rw [corr_mul hc,abs_mul,Nat.totient_mul hc,Nat.cast_mul,mul_pow,one_div,mul_inv]
  simpa only [one_div] using
    mul_le_mul (local_corr hp ho) (ih hu) (by positivity) (abs_nonneg _)

lemma row_zero (hr : ¬valid r) (t : ℝ) : row t r = 0 := by
  refine sum_eq_zero fun d hd => ?_
  unfold pick
  exact if_neg fun h => hr ((mem_support.mp hd).1.factor h)

def gap (s t : ℝ) (r : ℕ) :=
  row s r * ((μ r:ℝ)*row t r - 2/r.totient)

lemma gap_bound {C : ℝ} (hc : 1 ≤ C) (h : ∀ t, |basic t| ≤ C) (s t : ℝ) (r : ℕ) :
    |gap s t r| ≤ (2*C*(2*C+2))*|corr r| := by
  have hc0 : 0 ≤ C := by linarith
  by_cases hr : valid r
  · have hμ : |(μ r:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=r))
    have ha : |(μ r:ℝ)*row t r - 2/r.totient| ≤ 2*C/r.totient + 2/r.totient := by
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg (by positivity)).le)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (row_bound h hr t)
    rw [gap,abs_mul]
    refine (mul_le_mul (row_bound h hr s) ha (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (phi_corr hr) (by positivity))
    have := phi_pos hr.pos
    exact le_of_eq (by ring)
  rw [gap,row_zero hr,zero_mul,abs_zero]
  positivity

lemma gap_limit (r : ℕ) {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun x => gap (s x) (t x) r) atTop (𝓝 0) := by
  by_cases hr : valid r
  · have ha := ((row_limit hr).comp hs).mul
      ((((row_limit hr).comp ht).const_mul (μ r:ℝ)).sub_const (2/r.totient:ℝ))
    have hμ : (μ r:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hr.2
    have he : (μ r:ℝ) * (2*(μ r:ℝ)/r.totient) - 2/r.totient = 0 := by
      rw [← mul_div_assoc,mul_left_comm,← sq,hμ,mul_one,sub_self]
    rw [he,mul_zero] at ha
    exact ha
  simpa only [gap,row_zero hr,zero_mul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid smooth support mem_support pick shifted)
open TwinMain (singular)
open TwinCenter (weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

/-- Main term when one of the numbers must be prime. -/

def single (t : ℝ) :=
  ∑ d ∈ support t, logW t d / d.totient

/-- Main term, conditional on the two numbers being odd. -/

def pair (s t : ℝ) :=
  ∑ a ∈ support s, ∑ b ∈ support t, if a.Coprime b then
    (logW s a/a)*(logW t b/b) else 0

lemma single_smooth (t : ℝ) : single t = smooth (shifted 1) 1 t := by
  rw [single,support,sum_filter,smooth]
  refine sum_congr rfl fun d hd => ?_
  by_cases hv : valid d
  · simp [hv,shifted,hv.1,logW]
    ring
  rw [if_neg hv]
  exact Eq.symm (show TwinSelberg.reduced 0 t d = 0 from
    not_ne_iff.mp (fun h => hv (TwinSelberg.reduced_valid h)))

theorem single_limit : Tendsto single atTop (𝓝 singular) := by
  rw [show single = smooth (shifted 1) 1 from funext single_smooth]
  exact TwinSelberg.smooth_one_limit

lemma support_divisors (ha : a ∈ support t) :
    (support t).filter (· ∣ a) = a.divisors := by
  obtain ⟨hv,hu⟩ := mem_support.mp ha
  ext d
  simp only [mem_filter,mem_support,Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,hv.pos.ne'⟩,fun h => ⟨⟨hv.factor h.1,
    (Nat.le_of_dvd hv.pos h.1).trans hu⟩,h.1⟩⟩

lemma linear_divisors (ha : a ∈ support t) (v : ℝ) :
    (∑ r ∈ support t, pick r a (v / a) / r.totient) = v / a.totient := by
  have hv := (mem_support.mp ha).1
  have h0 := hv.pos
  have h1 := phi_pos h0
  simp_rw [pick,ite_div,zero_div]
  rw [← sum_filter,support_divisors ha]
  simp_rw [show ∀ r : ℕ, v / a / r.totient = (v/a)*(1/r.totient) by intro r;ring]
  rw [← mul_sum,TwinCenter.all_mass hv.2,weight_phi h0]
  field_simp

theorem single_rows (t : ℝ) :
    single t = ∑ r ∈ support t, row t r / r.totient := by
  simp_rw [row,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => (linear_divisors hd _).symm

lemma pair_divisors (ha : a ∈ support t) (b : ℕ) (v w : ℝ) :
    (∑ r ∈ support t, (μ r:ℝ) * pick r a v * pick r b w) =
      if a.Coprime b then v*w else 0 := by
  have h0 := (mem_support.mp ha).1.pos
  have h1 := Nat.gcd_pos_of_pos_left b h0
  have he : (support t).filter (fun r => r ∣ a ∧ r ∣ b) = (a.gcd b).divisors := by
    rw [← support_divisors (a:=a.gcd b) (by
      have hh : a.gcd b ∈ (support t).filter (· ∣ a) := by
        rw [support_divisors ha]
        exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,h0.ne'⟩
      exact (mem_filter.mp hh).1)]
    simp_rw [Nat.dvd_gcd_iff]
  have hc (r : ℕ) : (μ r:ℝ) * pick r a v * pick r b w =
      if r ∣ a ∧ r ∣ b then (μ r:ℝ)*(v*w) else 0 := by
    by_cases h : r ∣ a <;> by_cases k : r ∣ b <;> simp [pick,h,k,mul_assoc]
  simp_rw [hc]
  rw [← sum_filter,he,← sum_mul,TwinCenter.divisor_mobius,ite_mul,one_mul,zero_mul]

theorem pair_rows (s t : ℝ) :
    pair s t = ∑ r ∈ support s, row s r * ((μ r:ℝ) * row t r) := by
  symm
  simp_rw [row,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← pair_divisors ha]
  exact sum_congr rfl fun r _ => by ring
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (support mem_support pick)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (corr_summable)

lemma gap_sum (s t : ℝ) :
    (∑' r : ℕ, gap s t r) = pair s t - 2*single s := by
  rw [tsum_eq_sum (s:=support s)]
  · rw [pair_rows,single_rows,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by unfold gap;ring
  intro r hr
  have he : row s r = 0 := by
    refine sum_eq_zero fun d hd => ?_
    unfold pick
    refine if_neg fun h => hr ?_
    have hu : r ∈ (support s).filter (· ∣ d) := by
      rw [support_divisors hd]
      exact Nat.mem_divisors.mpr ⟨h,(mem_support.mp hd).1.pos.ne'⟩
    exact (mem_filter.mp hu).1
  rw [gap,he,zero_mul]

/-- The correlation density conditional on the two numbers being odd. -/

theorem pair_limit {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun x => pair (s x) (t x)) atTop (𝓝 (2*singular)) := by
  obtain ⟨C,hc,h⟩ := basic_bound
  have hu : Tendsto (fun x => ∑' r : ℕ, gap (s x) (t x) r)
      atTop (𝓝 (∑' _r : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (corr_summable.mul_left (2*C*(2*C+2)))
      (fun r => gap_limit r hs ht) ?_
    exact Eventually.of_forall fun x r => by
      rw [Real.norm_eq_abs]
      exact gap_bound hc h _ _ _
  simp only [gap_sum,tsum_zero] at hu
  simpa only [zero_add,Function.comp_apply,sub_add_cancel] using
    hu.add ((single_limit.comp hs).const_mul 2)
end
end TwinDual
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

lemma interval_error (hr : 0 < r) (x v : ℕ) :
    |(((Ioc x (2*x)).filter fun n => n ≡ v [MOD r]).card:ℝ) - (x:ℝ)/r| ≤ 1 := by
  let y : ℚ := (x:ℚ)/r
  let z : ℚ := ((x:ℚ)-v)/r
  have hc := Nat.Ioc_filter_modEq_card x (2*x) hr v
  rw [max_eq_left (sub_nonneg.mpr
    (Int.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le (α:=ℚ) |>.mpr (by omega : x ≤ 2*x)) (v:ℚ))
      (by positivity))))] at hc
  have hu : ((((2*x:ℕ):ℚ)-v)/r) = z + y := by
    unfold z y
    push_cast
    ring
  rw [hu] at hc
  have hq : |(((Ioc x (2*x)).filter fun n => n ≡ v [MOD r]).card:ℚ) - y| ≤ 1 := by
    rw [← Int.cast_natCast (R:=ℚ),hc,Int.cast_sub]
    change |(⌊z+y⌋:ℚ)-(⌊z⌋:ℚ)-y| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le z,Int.floor_le (z+y),Int.lt_floor_add_one z,
        Int.lt_floor_add_one (z+y)]
  have he := (Rat.cast_le (K:=ℝ)).mpr hq
  unfold y at he
  push_cast at he
  exact he

def odds (x : ℕ) := (Ioc x (2*x)).filter Odd

def lattice (x a b : ℕ) := (odds x).filter fun n => a ∣ n ∧ b ∣ n+2

lemma compatible (ha : Odd a) (h : n ∈ lattice x a b) : a.Coprime b := by
  obtain ⟨_,ha',hb'⟩ := mem_filter.mp h
  have hd : a.gcd b ∣ 2 := (Nat.dvd_add_right ((Nat.gcd_dvd_left a b).trans ha')).mp
    ((Nat.gcd_dvd_right a b).trans hb')
  exact Nat.eq_one_of_dvd_one (show a.gcd b ∣ 1 by
    rw [← (Nat.coprime_two_left.mpr ha).gcd_eq_one]
    exact Nat.dvd_gcd hd (Nat.gcd_dvd_left a b))

lemma combine {u v : ℕ} (hc : a.Coprime b) (n : ℕ) :
    (n ≡ u [MOD a] ∧ n ≡ v [MOD b]) ↔
      n ≡ (Nat.chineseRemainder hc u v).val [MOD a*b] := by
  have h := (Nat.chineseRemainder hc u v).property
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun t => ⟨t.1.trans h.1.symm,t.2.trans h.2.symm⟩,
    fun t => ⟨t.1.trans h.1,t.2.trans h.2⟩⟩

theorem lattice_error (ha : Odd a) (hb : Odd b) (x : ℕ) :
    |((lattice x a b).card:ℝ) - (if a.Coprime b then (x:ℝ)/(2*(a*b:ℕ)) else 0)| ≤ 1 := by
  by_cases hc : a.Coprime b
  · have h2 := Nat.coprime_two_left.mpr (Nat.odd_mul.mpr ⟨ha,hb⟩)
    let y := (Nat.chineseRemainder hc 0 (b-2)).val
    let v := (Nat.chineseRemainder h2 1 y).val
    have he : lattice x a b = (Ioc x (2*x)).filter (fun n => n ≡ v [MOD 2*(a*b)]) := by
      ext n
      have hh : (n ≡ (b-2) [MOD b]) ↔ b ∣ n+2 := by
        simpa only [Nat.ModEq,if_pos hb] using M511.res hb n
      have ho : (n ≡ 1 [MOD 2]) ↔ Odd n := by
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt (by norm_num : 1 < 2)] using
          (Nat.odd_iff (n:=n)).symm
      simp only [v,y,lattice,odds,mem_filter,← combine h2,← combine hc,hh,ho,
        Nat.modEq_zero_iff_dvd,and_assoc]
    rw [he,if_pos hc]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      interval_error (show 0 < 2*(a*b) from Nat.mul_pos (by decide) (Nat.mul_pos ha.pos hb.pos)) x v
  have he : lattice x a b = ∅ := eq_empty_of_forall_notMem fun _ h => hc (compatible ha h)
  simp [he,hc]
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (cap below_cap support mem_support)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

def both (x : ℕ) (s t : ℝ) : ℝ :=
  ∑ n ∈ odds x, cut n s * cut (n+2) t

lemma cut_sum (hn : Odd n) (t : ℝ) :
    cut n t = ∑ d ∈ support t, if d ∣ n then logW t d else 0 := by
  let W := fun d : ℕ => (μ d:ℝ)*max (t-Real.log d) 0
  have he : cut n t = ∑ d ∈ n.divisors with d ∈ support t, W d := by
    symm
    refine sum_filter_of_ne fun d hd h => ?_
    have h0 := Nat.pos_of_mem_divisors hd
    have hsf : Squarefree d := by
      by_contra hh
      simp [W,moebius_eq_zero_of_not_squarefree hh] at h
    have hu : Real.log d ≤ t := by
      by_contra hh
      simp [W,max_eq_right (sub_nonpos.mpr (le_of_not_ge hh))] at h
    exact mem_support.mpr ⟨⟨hn.of_dvd_nat (Nat.mem_divisors.mp hd).1,hsf⟩,(below_cap h0).mpr hu⟩
  have hd : n.divisors.filter (· ∈ support t) = (support t).filter (· ∣ n) := by
    ext d
    simp [Nat.mem_divisors,hn.pos.ne',and_comm]
  rw [he,hd,← sum_filter]
  refine sum_congr rfl fun d h => ?_
  obtain ⟨hv,hu⟩ := mem_support.mp (mem_filter.mp h).1
  exact congrArg ((μ d:ℝ)*·) (max_eq_left
    (sub_nonneg.mpr ((below_cap hv.pos).mp hu)))

lemma shift_odd (hn : Odd n) : Odd (n+2) := hn.add_even (by decide)

theorem both_sum (x : ℕ) (s t : ℝ) :
    both x s t = ∑ a ∈ support s, ∑ b ∈ support t,
      ((lattice x a b).card:ℝ) * (logW s a * logW t b) := by
  have h (n : ℕ) (hn : n ∈ odds x) : cut n s * cut (n+2) t =
      ∑ a ∈ support s, ∑ b ∈ support t, if a ∣ n ∧ b ∣ n+2 then
        logW s a * logW t b else 0 := by
    have ho := (mem_filter.mp hn).2
    rw [cut_sum ho,cut_sum (shift_odd ho),sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n+2 <;> simp [ha,hb]
  rw [both,sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,lattice]

lemma logW_bound (hd : d ∈ support t) : |logW t d| ≤ t := by
  obtain ⟨hv,hu⟩ := mem_support.mp hd
  have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  rw [logW, abs_mul,abs_of_nonneg (sub_nonneg.mpr ((below_cap hv.pos).mp hu))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr ((below_cap hv.pos).mp hu)) hμ).trans
    (sub_le_self _ (Real.log_natCast_nonneg d))

lemma support_size (t : ℝ) : ((support t).card:ℝ) ≤ Real.exp t := by
  refine le_trans (b:=(cap t:ℝ)) ?_ (Nat.floor_le (Real.exp_pos _).le)
  norm_cast
  exact (card_filter_le _ _).trans (by simp)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (support mem_support)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

lemma pair_error {s : ℝ} (ha : a ∈ support s) (hb : b ∈ support t) (x : ℕ) :
    |((lattice x a b).card:ℝ)*(logW s a * logW t b) -
        x/2*(if a.Coprime b then (logW s a/a)*(logW t b/b) else (0:ℝ))| ≤ s*t := by
  have h := lattice_error (mem_support.mp ha).1.1 (mem_support.mp hb).1.1 x
  have he : x/2*(if a.Coprime b then (logW s a/a)*(logW t b/b) else (0:ℝ)) =
      (if a.Coprime b then (x:ℝ)/(2*(a*b:ℕ)) else 0)*(logW s a * logW t b) := by
    split <;> push_cast <;> ring
  rw [he,← sub_mul,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) h).trans ?_
  exact mul_le_mul (logW_bound ha) (logW_bound hb) (abs_nonneg _)
    ((abs_nonneg _).trans (logW_bound ha))

theorem both_bound (x : ℕ) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |both x s t - (x:ℝ)/2*pair s t| ≤ Real.exp s * Real.exp t * (s*t) := by
  rw [both_sum,pair,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (a : ℕ) (ha : a ∈ support s) :
      |(∑ b ∈ support t, ((lattice x a b).card:ℝ)*(logW s a * logW t b)) -
        x/2*(∑ b ∈ support t, if a.Coprime b then
          (logW s a/a)*(logW t b/b) else (0:ℝ))| ≤
        ((support t).card:ℝ)*(s*t) := by
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=support t) (fun b hb => pair_error ha hb x)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (support_size _) (support_size _)
    (by positivity) (by positivity)) (by positivity)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (support mem_support)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinCenter (unit unit_pow unit_top pow_step beat_power log_3x)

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

lemma spare (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ t : ℕ, x ≤ t → t ≤ 3*x → (Real.log t)^B ≤ Real.exp (unit x) := by
  let k := ⌈max B 0⌉₊
  have hk : B ≤ k := (le_max_left _ _).trans (Nat.le_ceil _)
  filter_upwards [unit_top.eventually_ge_atTop 100,log_nat.eventually_ge_atTop 1,
    eventually_ge_atTop 1,unit_top.eventually (beat_power (401*k) 1)] with x hn hl hx h
  intro t ht hu
  have hn0 : 0 < unit x := by linarith
  have ht0 : 0 < t := hx.trans ht
  have hg : 1 ≤ Real.log t := hl.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr ht))
  have hf : Real.log t ≤ unit x^401 := by
    refine (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)).trans ?_
    refine (log_3x hx).trans ?_
    linarith only [pow_step hn (i:=400) (j:=401) (by decide),unit_pow x,hl]
  rw [one_mul,pow_mul] at h
  refine (Real.rpow_le_rpow_of_exponent_le hg hk).trans ?_
  rw [Real.rpow_natCast]
  exact (pow_le_pow_left₀ (by linarith) hf k).trans
    (h.trans (Real.exp_le_exp.mpr (by linarith)))

lemma below_level (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ t : ℕ, x ≤ t → t ≤ 3*x → ∀ s, s ≤ edge x →
      support s ⊆ Icc 1 ⌊Real.sqrt t / Real.log t ^ B⌋₊ := by
  filter_upwards [spare B,eventually_ge_atTop 2] with x h hx
  intro t ht hu s hs d hd
  obtain ⟨hv,hl⟩ := mem_support.mp hd
  have hp : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  refine mem_Icc.mpr ⟨hv.pos,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)⟩
  have h1 : (d:ℝ) ≤ Real.exp (edge x) :=
    ((Nat.le_floor_iff (Real.exp_pos _).le).mp hl).trans (Real.exp_le_exp.mpr hs)
  refine (mul_le_mul h1 (h _ ht hu) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,edge,sub_add_cancel,← Real.log_sqrt (by positivity),
    Real.exp_log (by positivity)]
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr ht)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinCenter (unit unit_top)

lemma lattice_small :
    ∀ᶠ x : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ edge x → 0 ≤ t → t ≤ edge x →
      Real.exp s * Real.exp t * (s*t) ≤ (x:ℝ) / Real.log x := by
  filter_upwards [spare 3,log_nat.eventually_gt_atTop 0,eventually_ge_atTop 1,
    unit_top.eventually_ge_atTop 0] with x h hl hx hn
  intro s t hs hs' ht ht'
  have hg := h x le_rfl (by omega)
  rw [Real.rpow_ofNat] at hg
  rw [le_div_iff₀ hl,mul_assoc]
  have hu : s*t*Real.log x ≤ Real.exp (unit x) := by
    refine le_trans ?_ hg
    rw [pow_succ,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hs'.trans (edge_le x))
      (ht'.trans (edge_le x)) ht hl.le) hl.le
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Real.exp s * Real.exp t)).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  refine (Real.exp_le_exp.mpr (show s+t+unit x ≤ Real.log x by
    unfold edge at hs' ht'
    linarith)).trans_eq (Real.exp_log (by positivity))

theorem both_limit {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (he : ∀ᶠ x in atTop, s x ≤ edge x ∧ t x ≤ edge x) :
    Tendsto (fun x => both x (s x) (t x) / x) atTop (𝓝 singular) := by
  have hz : Tendsto (fun x => both x (s x) (t x) / x - pair (s x) (t x)/2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp log_nat)
    filter_upwards [hs.eventually_ge_atTop 0,ht.eventually_ge_atTop 0,he,lattice_small,
      eventually_gt_atTop 0] with x ha hb hu h hx
    have hh := (both_bound x ha hb).trans (h _ _ ha hu.1 hb hu.2)
    rw [Real.norm_eq_abs,show both x (s x) (t x) / x - pair (s x) (t x) / 2 =
      (both x (s x) (t x) - x/2 * pair (s x) (t x))/x by field_simp,
      abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x)]
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
    change (x:ℝ) / Real.log x / x = (Real.log x)⁻¹
    rw [div_right_comm,div_self (by positivity),one_div]
  simpa only [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using hz.add ((pair_limit hs ht).div_const 2)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (support)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (residue residue_cop prefixSum)

theorem edge_bv (A : ℕ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ s ≤ edge x, ∀ b : Bool, ∀ t : ℕ, x ≤ t → t ≤ 3*x →
      (∑ q ∈ support s, |prefixSum b q t - (t:ℝ) / q.totient|) ≤
        C*x / Real.log x ^ A := by
  obtain ⟨B,C,h⟩ := PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
    (A:ℝ) (by positivity)
  let D := max C 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨3*D,by positivity,?_⟩
  filter_upwards [below_level B,eventually_ge_atTop 2] with x hs hx
  intro s he b t ht hu
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast hx.trans ht
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hx1 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hl := Real.log_le_log hx0 (Nat.cast_le.mpr ht)
  have hp := h t ht' (residue b) (residue_cop b)
  rw [Nat.floor_natCast,Real.rpow_natCast] at hp
  refine (sum_le_sum_of_subset_of_nonneg (hs t ht hu s he) (fun _ _ _ => abs_nonneg _)).trans
    (hp.trans ?_)
  have hc : C*t ≤ 3*D*x := by
    have hv : (t:ℝ) ≤ 3*x := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg t)).trans ?_
    exact (mul_le_mul_of_nonneg_left hv hd.le).trans_eq (by unfold D;ring)
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hx1.le hl A))
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (support)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (offset theta residue residue_dvd prefixSum)
variable {y q : ℕ}

def progression (b : Bool) (x y q : ℕ) := ∑ n ∈ Ioc x y with q ∣ n+offset (!b),
  theta (n+offset b)

lemma window_exact (b : Bool) {x y : ℕ} (hy : x ≤ y) {q : ℕ} (ho : Odd q) :
    progression b x y q = prefixSum b q (y+offset b) - prefixSum b q (x+offset b) := by
  let f := fun p : ℕ => if p%q = (residue b q)%q then theta p else 0
  have hh (t : ℕ) : prefixSum b q t = ∑ p ∈ range (t+1), f p := by
    rw [prefixSum,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold f theta
    by_cases h : p.Prime <;> simp [h]
  have hs : range (x+offset b+1) ⊆ range (y+offset b+1) :=
    range_mono (by omega)
  rw [hh,hh,← sum_sdiff hs,add_sub_cancel_right,progression,sum_filter]
  refine sum_bij' (fun n _ => n+offset b) (fun p _ => p-offset b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Ioc] at hn
    simp only [Finset.mem_sdiff,mem_range]
    omega
  · intro p hp
    simp only [Finset.mem_sdiff,mem_range] at hp
    rw [mem_Ioc]
    omega
  · intro n _;omega
  · intro p hp
    simp only [Finset.mem_sdiff,mem_range] at hp
    omega
  intro n _
  simp only [f,residue_dvd ho]

lemma progression_error (b : Bool) (hy : x ≤ y) (ho : Odd q) :
    |progression b x y q - ((y:ℝ) - x) / q.totient| ≤
      |prefixSum b q (y+offset b) - ((y+offset b:ℕ):ℝ)/q.totient| +
      |prefixSum b q (x+offset b) - ((x+offset b:ℕ):ℝ)/q.totient| := by
  rw [window_exact b hy ho]
  refine le_trans ?_ (abs_sub _ _)
  push_cast
  exact le_of_eq (congrArg abs (by ring))

def marked (b : Bool) (t : ℝ) (n : ℕ) :=
  theta (n+offset b) * cut (n+offset (!b)) t

lemma prime_odd (b : Bool) (hn : 2 < n) (hp : (n+offset b).Prime) :
    Odd n ∧ Odd (n+offset (!b)) := by
  have h := hp.odd_of_ne_two (by omega)
  have ho : Odd n := by
    cases b <;> simp [offset,Nat.odd_iff] at h ⊢ <;> omega
  refine ⟨ho,?_⟩
  cases b
  · exact shift_odd ho
  exact ho

theorem marked_sum (b : Bool) (t : ℝ) (hx : 2 ≤ x) (y : ℕ) :
    ∑ n ∈ Ioc x y, marked b t n =
      ∑ q ∈ support t, logW t q * progression b x y q := by
  have he (n : ℕ) (hn : n ∈ Ioc x y) : marked b t n =
      ∑ q ∈ support t, logW t q * (if q ∣ n+offset (!b) then theta (n+offset b) else 0) := by
    by_cases hp : (n+offset b).Prime
    · have ho := (prime_odd b (hx.trans_lt (mem_Ioc.mp hn).1) hp).2
      rw [marked,cut_sum ho,mul_sum]
      refine sum_congr rfl fun q _ => ?_
      split <;> ring
    simp [marked,theta,hp]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [progression,sum_filter,mul_sum]
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (support mem_support)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (offset offset_le)
variable {y q : ℕ}

lemma compare_marked (b : Bool) (hx : 2 ≤ x) (hy : x ≤ y) (ht : t ≤ edge x) :
    |∑ n ∈ Ioc x y, (marked b t n - single t)| ≤
      Real.log x * ∑ q ∈ support t, |progression b x y q - ((y:ℝ)-x)/q.totient| := by
  rw [sum_sub_distrib,marked_sum b t hx,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hy,
    single,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  rw [show logW t q * progression b x y q - ((y:ℝ)-x)*(logW t q / q.totient) =
      logW t q*(progression b x y q - ((y:ℝ)-x)/q.totient) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right ((logW_bound hq).trans (ht.trans (edge_le x)))
    (abs_nonneg _)

/-- Uniform in the endpoint y and in the logarithmic cutoff t. -/

theorem marked_error :
    ∀ᶠ x : ℕ in atTop, ∀ t ≤ edge x, ∀ b : Bool, ∀ y : ℕ, x ≤ y → y ≤ 2*x →
      |∑ n ∈ Ioc x y, (marked b t n - single t)| ≤ (x:ℝ) / Real.log x := by
  obtain ⟨C,hc,h⟩ := edge_bv 3 (by decide)
  filter_upwards [h,eventually_ge_atTop 2,log_nat.eventually_ge_atTop (2*C)] with x hh hx hl
  intro t ht b y hy hu
  have hlog : 0 < Real.log x := by linarith
  have ho := offset_le b
  have hp := hh _ ht b (y+offset b) (by omega) (by omega)
  have hq := hh _ ht b (x+offset b) (by omega) (by omega)
  have hv := add_le_add hp hq
  rw [← sum_add_distrib] at hv
  refine (compare_marked b hx hy ht).trans ?_
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum (fun q hq =>
      progression_error b hy (mem_support.mp hq).1.1)).trans hv) hlog.le).trans ?_
  field_simp
  linarith only [hl]
end
end TwinDual
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinCenter (log_3x)
open TwinSelberg (offset offset_le)
variable {y q : ℕ}

/-- Partial summation when the partial sums start at the left endpoint. -/

lemma prefix_control (f g : ℕ → ℝ) (hx : x ≤ n) {H : ℝ}
    (hh : 0 ≤ H) (hf : f x ≤ 1) (hp : 0 ≤ f n)
    (hm : ∀ j, x ≤ j → j < n → f (j+1) ≤ f j)
    (he : ∀ j, x ≤ j → j ≤ n → |∑ i ∈ Ioc x j, g i| ≤ H) :
    |∑ i ∈ Ioc x n, g i * f i| ≤ H := by
  let S := fun j => ∑ i ∈ Ioc x j, g i
  have h : ∀ k, x ≤ k → k ≤ n →
      |(∑ i ∈ Ioc x k, g i * f i) - S k * f k| ≤ (1-f k)*H := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      simpa [S] using mul_nonneg (sub_nonneg.mpr hf) hh
    | succ k hk ih =>
      intro hu
      have hl := hm k hk hu
      have hs : S (k+1) = S k + g (k+1) := sum_Ioc_succ_top hk _
      rw [sum_Ioc_succ_top hk,hs,show
        (∑ i ∈ Ioc x k, g i * f i) + g (k+1)*f (k+1) - (S k + g (k+1)) * f (k+1) =
          ((∑ i ∈ Ioc x k, g i * f i)-S k * f k)+S k*(f k - f (k+1)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
      have hg : |S k| ≤ H := he k hk (by omega)
      linarith only [ih (by omega), mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hl)]
  have ha := abs_add_le ((∑ i ∈ Ioc x n, g i * f i)-S n * f n) (S n * f n)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hp] at ha
  have hg : |S n| ≤ H := he n hx le_rfl
  linarith only [ha,h n hx le_rfl,mul_le_mul_of_nonneg_right hg hp]

def unlog (x : ℕ) (b : Bool) (n : ℕ) := Real.log x / Real.log (n+offset b:ℕ)

lemma log_band (hx : 2 ≤ x) (b : Bool) (hn : x ≤ n) (hu : n ≤ 2*x) :
    Real.log x ≤ Real.log (n+offset b:ℕ) ∧ Real.log (n+offset b:ℕ) ≤ Real.log x + 2 := by
  have := offset_le b
  exact ⟨Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega)),
    (Real.log_le_log (by exact_mod_cast (show 0 < n+offset b by omega))
      (Nat.cast_le.mpr (by omega : n+offset b ≤ 3*x))).trans (log_3x (by omega))⟩

lemma unlog_control (hx : 2 ≤ x) (b : Bool) (g : ℕ → ℝ) {H : ℝ}
    (hh : 0 ≤ H) (he : ∀ j, x ≤ j → j ≤ 2*x → |∑ i ∈ Ioc x j, g i| ≤ H) :
    |∑ i ∈ Ioc x (2*x), g i * unlog x b i| ≤ H := by
  have h : ∀ j ≥ x, 0 < Real.log (j+offset b:ℕ) :=
    fun j hj => Real.log_pos (by exact_mod_cast (show 1 < j+offset b by omega))
  refine prefix_control _ _ (by omega) hh ?_ ?_ ?_ he
  · exact (div_le_one (h x le_rfl)).mpr (log_band hx b le_rfl (by omega)).1
  · exact div_nonneg (Real.log_natCast_nonneg _) (h _ (by omega)).le
  intro j hj hu
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (h _ hj)
    (Real.log_le_log (by exact_mod_cast (show 0 < j+offset b by omega))
      (Nat.cast_le.mpr (by omega)))
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
variable {y q : ℕ}

def approx (x : ℕ) (b : Bool) := ∑ n ∈ Ioc x (2*x), unlog x b n

lemma approx_error (hx : 2 ≤ x) (b : Bool) :
    |approx x b - (x:ℝ)| ≤ (x:ℝ)*(2 / Real.log x) := by
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have h (n : ℕ) (hn : n ∈ Ioc x (2*x)) : |unlog x b n - 1| ≤ 2 / Real.log x := by
    obtain ⟨hl,hu⟩ := log_band hx b (mem_Ioc.mp hn).1.le (mem_Ioc.mp hn).2
    have hu' := hlog.trans_le hl
    rw [abs_sub_comm,unlog,abs_of_nonneg (sub_nonneg.mpr ((div_le_one hu').mpr hl)),
      one_sub_div hu'.ne']
    exact div_le_div₀ (by linarith) (by linarith) hlog hl
  have he : ∀ v : ℝ, (∑ _n ∈ Ioc x (2*x), v) = (x:ℝ)*v := by
    intro v
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*x-x=x by omega]
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_sub_distrib,he,mul_one,he] at hh
  exact hh

theorem approx_limit (b : Bool) :
    Tendsto (fun x : ℕ => approx x b / x) atTop (𝓝 1) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop log_nat : Tendsto (fun x : ℕ => 2 / Real.log x) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.dist_eq,div_sub_one (by positivity : (x:ℝ) ≠ 0),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),div_le_iff₀ (by positivity),mul_comm]
  exact approx_error hx b
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (offset theta)
variable {y q : ℕ}

def mixed (b : Bool) (x : ℕ) (t : ℝ) :=
  ∑ n ∈ odds x with (n+offset b).Prime, cut (n+offset (!b)) t

lemma marked_unlog (b : Bool) (hx : 2 ≤ x) (t : ℝ) :
    (∑ n ∈ Ioc x (2*x), (marked b t n - single t)*unlog x b n) =
      Real.log x * mixed b x t - single t * approx x b := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib,← mul_sum,approx,mixed,sum_filter,odds,sum_filter]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' := hx.trans_lt (mem_Ioc.mp hn).1
  by_cases hp : (n+offset b).Prime
  · have ho := (prime_odd b hn' hp).1
    have hl : 0 < Real.log (n+offset b:ℕ) := Real.log_pos
      (by exact_mod_cast (show 1 < n+offset b by omega))
    rw [marked,theta,if_pos hp,if_pos ho,if_pos hp,unlog]
    field_simp
  simp [marked,theta,hp]

theorem mixed_error :
    ∀ᶠ x : ℕ in atTop, ∀ t ≤ edge x, ∀ b : Bool,
      |Real.log x * mixed b x t - single t * approx x b| ≤ (x:ℝ) / Real.log x := by
  filter_upwards [marked_error,eventually_ge_atTop 2] with x h hx
  intro t ht b
  rw [← marked_unlog b hx]
  exact unlog_control hx b (fun n => marked b t n - single t)
    (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (h _ ht b)

theorem mixed_limit (b : Bool) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (he : ∀ᶠ x in atTop, s x ≤ edge x) :
    Tendsto (fun x : ℕ => Real.log x * mixed b x (s x) / x) atTop (𝓝 singular) := by
  have hz : Tendsto (fun x : ℕ => Real.log x * mixed b x (s x) / x -
      single (s x) * (approx x b / x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp log_nat)
    filter_upwards [he,mixed_error,eventually_gt_atTop 0] with x hu h hx
    rw [Real.norm_eq_abs,← mul_div_assoc,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x)]
    refine (div_le_div_of_nonneg_right (h _ hu b) (by positivity)).trans_eq ?_
    change (x:ℝ) / Real.log x / x = (Real.log x)⁻¹
    rw [div_right_comm,div_self (by positivity),one_div]
  simpa only [sub_add_cancel,zero_add,Function.comp_apply,mul_one] using
    hz.add ((single_limit.comp hs).mul (approx_limit b))
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinCenter (cut)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (offset)
variable {y q : ℕ}
open TwinBilinear (window)

def composites (x : ℕ) :=
  (odds x).filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime

def paritySum (x : ℕ) (s t : ℝ) :=
  ∑ n ∈ composites x, cut n s * cut (n+2) t

def twins (x : ℕ) :=
  (window x).filter fun n => (n+2).Prime

lemma cut_prime (hp : n.Prime) (ht : 0 ≤ t) (hu : t ≤ Real.log n) : cut n t = t := by
  rw [cut,hp.divisors,sum_insert (by simpa using hp.ne_one.symm),sum_singleton]
  simp [max_eq_left ht,max_eq_right (sub_nonpos.mpr hu)]

lemma twins_as_filter (hx : 2 ≤ x) :
    twins x = (odds x).filter fun n => n.Prime ∧ (n+2).Prime := by
  ext n
  simp only [twins,window,mem_filter,odds,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.1.1,h.1.2.odd_of_ne_two (by have := h.1.1.1;omega)⟩,h.1.2,h.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩⟩

theorem parity_split (hx : 2 ≤ x) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s ≤ edge x) (hv : t ≤ edge x) :
    paritySum x s t = both x s t - s*mixed false x t - t*mixed true x s +
      ((twins x).card:ℝ)*(s*t) := by
  rw [← nsmul_eq_mul,← sum_const,twins_as_filter hx,paritySum,composites,
    both,mixed,mixed,sum_filter,sum_filter,sum_filter,sum_filter,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h1 : Real.log x ≤ Real.log n :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hn'.le)
  have h2 : Real.log x ≤ Real.log (n+2:ℕ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
  by_cases hp : n.Prime
  · have he := cut_prime hp hs (hu.trans ((edge_le x).trans h1))
    by_cases hq : (n+2).Prime
    · have hf := cut_prime hq ht (hv.trans ((edge_le x).trans h2))
      simp [offset,hp,hq,he,hf]
      ring
    simp [offset,hp,hq,he]
  by_cases hq : (n+2).Prime
  · have hf := cut_prime hq ht (hv.trans ((edge_le x).trans h2))
    simp [offset,hp,hq,hf]
    ring
  simp [offset,hp,hq]
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
variable {y q : ℕ}

/-- The complete contribution of pairs of composites after the two prime sums
are removed. No estimate for the twin count is used in this identity. -/

theorem composite_limit {s t : ℕ → ℝ} {α β : ℝ}
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (he : ∀ᶠ x in atTop, s x ≤ edge x ∧ t x ≤ edge x)
    (ha : Tendsto (fun x => s x / Real.log x) atTop (𝓝 α))
    (hb : Tendsto (fun x => t x / Real.log x) atTop (𝓝 β)) :
    Tendsto (fun x => paritySum x (s x) (t x) / x -
      ((twins x).card:ℝ) * (s x * t x) / x) atTop (𝓝 ((1-α-β)*singular)) := by
  have hf := mixed_limit false ht (he.mono fun _ h => h.2)
  have hg := mixed_limit true hs (he.mono fun _ h => h.1)
  rw [show (1-α-β)*singular = singular-α*singular-β*singular by ring]
  refine (((both_limit hs ht he).sub (ha.mul hf)).sub (hb.mul hg)).congr' ?_
  filter_upwards [eventually_ge_atTop 2,log_nat.eventually_gt_atTop 0,
    hs.eventually_ge_atTop 0,ht.eventually_ge_atTop 0,he] with x hx hl hu hv h
  rw [parity_split hx hu hv h.1 h.2]
  field_simp
  ring
end
end TwinDual
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
variable {y q : ℕ}

def scaled (x : ℕ) := ((twins x).card:ℝ) * (Real.log x)^2 / x
end
end TwinDual
end

section
namespace TwinQuadratic
open Filter Finset ArithmeticFunction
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
namespace TwinPlateau
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P I M A : Finset ℕ} {n p d a b m q x j k : ℕ}
variable {L r c t u v w y z ε δ β : ℝ}
variable {S W : Finset ℕ} {a b d e : ℕ} {s R : ℝ}
open TwinSelberg (scale)
variable {i : Bool}

lemma scale_edge (hr : r < 1/2) : ∀ᶠ x : ℕ in atTop, scale r x ≤ TwinDual.edge x := by
  filter_upwards [TwinDual.edge_ratio.eventually_const_lt hr, log_nat.eventually_gt_atTop 0]
    with x hx hl
  exact ((lt_div_iff₀ hl).mp hx).le

lemma scale_ratio (r : ℝ) :
    Tendsto (fun x : ℕ => scale r x / Real.log x) atTop (𝓝 r) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [log_nat.eventually_gt_atTop 0] with x hl
  simp [scale,hl.ne']
end
end TwinPlateau
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
variable {w f g : ℕ → ℝ}

def part (x p : ℕ) := Real.log p / Real.log x

lemma part_nn (x p : ℕ) : 0 ≤ part x p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open TwinCenter (cut)
open MeasureTheory (volume)

/-- Möbius inversion of the kth positive-part power in units of log x. -/

def curve (x m k : ℕ) (t : ℝ) :=
  ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - part x d) 0)^k

lemma curve_cont (x m k : ℕ) : Continuous (curve x m k) := by
  unfold curve
  fun_prop

lemma curve_linear (hx : 0 < Real.log x) (m : ℕ) (t : ℝ) :
    curve x m 1 t = cut m (t*Real.log x) / Real.log x := by
  rw [curve,cut,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [pow_one,mul_div_assoc,←max_div_div_right hx.le,sub_div,
    mul_div_cancel_right₀ _ hx.ne',zero_div,part]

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
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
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
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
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
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}

def mainA (s : ℝ) (k : ℕ) := lift (clip s (fun u => 3*u^2)) k 1

def mainB (s : ℝ) (k : ℕ) := lift (clip s (fun u => u^3)) k 1

lemma modelA (k : ℕ) (t : ℝ) : lift (fun u => 3*u^2) k t = (k+3:ℝ) * t^(k+2) := by
  induction k generalizing t with
  | zero => simp [lift]
  | succ k ih =>
    simp only [lift,ih]
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : k+2+1 ≠ 0),sub_zero]
    push_cast
    rw [show k+1+2=k+2+1 by omega]
    field_simp
    ring

lemma modelB (k : ℕ) (t : ℝ) : lift (fun u => u^3) k t = t^(k+3) := by
  induction k generalizing t with
  | zero => simp [lift]
  | succ k ih =>
    simp only [lift,ih]
    rw [integral_pow,zero_pow (by omega : k+3+1 ≠ 0),sub_zero]
    push_cast
    rw [show k+1+3=k+3+1 by omega]
    field_simp
    ring

lemma shapeA (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    |mainA s k| ≤ 3*growth k ∧
    |mainA s k - (k+3:ℝ)| ≤ 6*growth k*(1-s)^k := by
  have hc : Continuous (fun u : ℝ => 3*u^2) := by fun_prop
  have hb : ∀ u ∈ Set.Icc (0:ℝ) 1, |3*u^2| ≤ 3 := by
    intro u hu
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 3*u^2)]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hu.1 hu.2)
  have h := clip_unit hc (by norm_num) hs hb k
  have hd := clip_gap hc hs hs' (fun u hu => hb u ⟨hs.trans hu.1,hu.2⟩) k
  rw [modelA,one_pow,mul_one,abs_sub_comm] at hd
  exact ⟨h.trans_eq (mul_comm _ _), hd.trans_eq (by ring)⟩

lemma shapeB (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) :
    |mainB s k| ≤ growth k ∧ |mainB s k - 1| ≤ 2*growth k*(1-s)^k := by
  have hc : Continuous (fun u : ℝ => u^3) := by fun_prop
  have hb : ∀ u ∈ Set.Icc (0:ℝ) 1, |u^3| ≤ 1 := by
    intro u hu
    rw [abs_of_nonneg (pow_nonneg hu.1 _)]
    exact pow_le_one₀ hu.1 hu.2
  have h := clip_unit hc (by norm_num) hs hb k
  have hd := clip_gap hc hs hs' (fun u hu => hb u ⟨hs.trans hu.1,hu.2⟩) k
  rw [modelB,one_pow,abs_sub_comm] at hd
  exact ⟨h.trans_eq (mul_one _),hd.trans_eq (by ring)⟩

lemma long_enough (k : ℕ) : 1 ≤ growth k ∧ (k:ℝ)+3 ≤ 3*growth k := by
  have h := one_add_mul_le_pow (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (-2:ℝ) ≤ k) 3
  have ht : (0:ℝ) ≤ k := by positivity
  unfold growth
  rw [add_comm (k:ℝ) 1]
  push_cast at h
  constructor <;> linarith
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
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

def expect (s : ℝ) (k : ℕ) (S T : ℝ) :=
  (mainA s k * mainA s k - mainA s k * mainB s k - mainB s k * mainA s k)*S +
    mainB s k * mainB s k*T

def center (k : ℕ) (S : ℝ) := ((k:ℝ)^2-2*k)*S

lemma main_close (hs : 0 ≤ s) (hs' : s ≤ 1) (k : ℕ) (S T : ℝ) :
    |expect s k S T - (center (k+3) S + T)| ≤
      (60 * |S| + 4 * |T|) * err s k := by
  obtain ⟨ha,h1⟩ := shapeA hs hs' k
  obtain ⟨hb,h2⟩ := shapeB hs hs' k
  have hc : |(k:ℝ)+3| ≤ 3*growth k := by
    rw [abs_of_pos (by positivity : (0:ℝ) < k+3)]
    exact (long_enough k).2
  have hd : |(1:ℝ)| ≤ growth k := by rw [abs_one];exact (long_enough k).1
  have h3 := compare_mul ha hc h1 h1
  have h4 := compare_mul ha hd h1 h2
  have h5 := compare_mul hb hd h2 h2
  let A := mainA s k
  let B := mainB s k
  let P := (k:ℝ)+3
  have ht : |(A*A-P*P) - ((A*B-P*1)+(A*B-P*1))| ≤ 60 * err s k := by
    exact (abs_sub _ _).trans ((add_le_add h3 ((abs_add_le _ _).trans
      (add_le_add h4 h4))).trans_eq (by unfold err;ring))
  have hu : |B*B-1*1| ≤ 4 * err s k := h5.trans_eq (by unfold err;ring)
  rw [show expect s k S T - (center (k+3) S + T) =
    ((A*A-P*P) - ((A*B-P*1)+(A*B-P*1)))*S + (B*B-1*1)*T by
      unfold expect center A P B;push_cast;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))).trans_eq (by ring)
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}

/-- Order k+3, with the third-order function kept constant after s. -/

def short (s : ℝ) (k x m : ℕ) := lift (clip s (curve x m 3)) k 1
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (composites)

def proxy (s : ℝ) (k x : ℕ) :=
  (Real.log x)^2/x * ∑ n ∈ composites x, short s k x n * short s k x (n+2)
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (row row_bound single single_rows pair pair_rows)
open TwinSelberg (valid support corr corr_summable)

lemma rows_uniform :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s, |single s| ≤ B) ∧ (∀ s t, |pair s t| ≤ B) := by
  obtain ⟨M,hM,hm⟩ := TwinDual.basic_bound
  have h0 : 0 ≤ M := by linarith
  let b := fun r : ℕ => (2*M)^2 * |corr r|
  have hb : ∀ r, 0 ≤ b r := fun r => by unfold b; positivity
  have hc : Summable b := corr_summable.mul_left _
  refine ⟨∑' r, b r,tsum_nonneg hb,?_⟩
  have aux (s : ℝ) (f : ℕ → ℝ) (hf : ∀ r, valid r → |f r| ≤ 2*M/r.totient) :
      |∑ r ∈ support s, row s r * f r| ≤ ∑' r, b r := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (hc.sum_le_tsum _
      fun r _ => hb r))
    intro r hr
    have hv := (TwinSelberg.mem_support.mp hr).1
    rw [abs_mul]
    refine (mul_le_mul (row_bound hm hv _) (hf _ hv) (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (TwinDual.phi_corr hv) (sq_nonneg (2*M)))
    exact le_of_eq (by ring)
  constructor
  · intro s
    rw [single_rows]
    simp_rw [show ∀ r : ℕ, row s r/r.totient = row s r * (1/r.totient) by intro r;ring]
    refine aux s (fun r => 1/(r.totient:ℝ)) ?_
    intro r _
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/r.totient)]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  intro s t
  rw [pair_rows]
  refine aux s (fun r => (μ r:ℝ)*row t r) ?_
  intro r hr
  rw [abs_mul]
  have hμ : |(μ r:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=r))
  exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (row_bound hm hr _)
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (edge both both_bound mixed mixed_error approx approx_limit pair)

lemma adjust {u v H : ℝ} (hx : (0:ℝ) < x) (hl : 1 ≤ Real.log x)
    (h : |u-v| ≤ x/Real.log x) (hv : |v/x| ≤ H) : |u/x| ≤ 1+H := by
  have ha : |(u-v)/x| ≤ 1 := by
    rw [abs_div,abs_of_pos hx,div_le_iff₀ hx,one_mul]
    exact h.trans (div_le_self hx.le hl)
  refine le_trans ?_ (add_le_add ha hv)
  simpa only [sub_div,sub_add_cancel] using abs_add_le ((u-v)/x) (v/x)

theorem uniform_terms :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
      (∀ s t : ℝ, 0 ≤ s → s ≤ edge x → 0 ≤ t → t ≤ edge x → |both x s t/x| ≤ C) ∧
      (∀ t ≤ edge x, ∀ b, |Real.log x * mixed b x t / x| ≤ C) := by
  obtain ⟨B,hB,hs,hp⟩ := rows_uniform
  refine ⟨1+B*2,by positivity,?_⟩
  have ap (b : Bool) : ∀ᶠ x in atTop, |approx x b / x| ≤ 2 := by
    filter_upwards [(approx_limit b).abs.eventually_le_const
      (by norm_num : |(1:ℝ)| < 2)] with x h
    exact h
  filter_upwards [eventually_gt_atTop 0,log_nat.eventually_ge_atTop 1,ap true,ap false,
    mixed_error,TwinDual.lattice_small] with x hx hl hy hn he hj
  have hx' : (0:ℝ) < x := by positivity
  constructor
  · intro s t hs hs' ht ht'
    refine adjust hx' hl ((both_bound x hs ht).trans (hj _ _ hs hs' ht ht')) ?_
    rw [show (x:ℝ)/2*pair s t/x = pair s t / 2 by field_simp,abs_div]
    norm_num
    linarith [hp s t]
  intro t ht b
  refine adjust hx' hl (he _ ht b) ?_
  rw [mul_div_assoc,abs_mul]
  refine mul_le_mul (hs t) ?_ (abs_nonneg _) hB
  cases b
  · exact hn
  · exact hy
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinBilinear (log_nat)
open TwinMain (singular)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (composites scaled)
open TwinMain (singular)
open TwinDual (edge mixed paritySum parity_split twins)
open TwinSelberg (scale)

def kernel (x : ℕ) (s t : ℝ) :=
  (Real.log x)^2 / x * (∑ n ∈ composites x, curve x n 1 s * curve x (n+2) 1 t) -
    s*t*scaled x

lemma kernel_eq (hx : 0 < Real.log x) (s t : ℝ) :
    kernel x s t = paritySum x (scale s x) (scale t x)/x -
      ((twins x).card:ℝ)*(scale s x * scale t x)/x := by
  rw [kernel,paritySum,scaled,mul_sum,sum_div]
  unfold scale
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    rw [curve_linear hx,curve_linear hx]
    field_simp
  ring

theorem kernel_limit (hs : 0 < s) (ht : 0 < t) (hs' : s < 1/2) (ht' : t < 1/2) :
    Tendsto (fun x : ℕ => kernel x s t) atTop (𝓝 ((1-s-t)*singular)) := by
  refine (TwinDual.composite_limit (TwinSelberg.scale_top hs) (TwinSelberg.scale_top ht)
    ((TwinPlateau.scale_edge hs').and (TwinPlateau.scale_edge ht'))
    (TwinPlateau.scale_ratio s) (TwinPlateau.scale_ratio t)).congr' ?_
  exact (log_nat.eventually_gt_atTop 0).mono fun _ hx => (kernel_eq hx _ _).symm

theorem kernel_uniform (hR : R < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) R, ∀ t ∈ Set.Icc (0:ℝ) R,
      |kernel x s t| ≤ C := by
  obtain ⟨B,hB,h⟩ := uniform_terms
  refine ⟨B+B+B,by positivity,?_⟩
  filter_upwards [h,TwinPlateau.scale_edge hR,log_nat.eventually_gt_atTop 0,
    eventually_ge_atTop 2] with x he hu hx hx'
  intro s hs t ht
  have ss : 0 ≤ scale s x := mul_nonneg hs.1 hx.le
  have tt : 0 ≤ scale t x := mul_nonneg ht.1 hx.le
  have ss' : scale s x ≤ edge x := (mul_le_mul_of_nonneg_right hs.2 hx.le).trans hu
  have tt' : scale t x ≤ edge x := (mul_le_mul_of_nonneg_right ht.2 hx.le).trans hu
  have mul {u v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) R) (hu : u ≤ edge x) (a : Bool) :
      |scale v x * mixed a x u / x| ≤ B := by
    rw [scale,mul_assoc,mul_div_assoc,abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv.2.trans (by linarith))).trans
      (he.2 u hu a)
  rw [kernel_eq hx,parity_split hx' ss tt ss' tt',add_div,add_sub_cancel_right,sub_div,sub_div]
  refine (abs_sub _ _).trans (add_le_add ?_ (mul ht ss' true))
  exact (abs_sub _ _).trans (add_le_add (he.1 _ _ ss ss' tt tt') (mul hs tt' false))
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
variable {T U : (ℝ → ℝ) → ℝ → ℝ} {S : ℝ}

/-- Operations used between the cutoff intervals [0,a] and [0,b].
Pointwise limits are required only off the lower endpoint. -/

structure Acts (a b : ℝ) (T : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  cont : ∀ {F}, Continuous F → Continuous (T F)
  sub : ∀ {F G}, Continuous F → Continuous G →
    T (fun t => F t - G t) = fun t => T F t - T G t
  mul : ∀ (F c), T (fun t => F t * c) = fun t => T F t * c
  bound : ∀ C : ℝ, 0 ≤ C → ∃ D : ℝ, 0 ≤ D ∧
    ∀ F, (∀ t ∈ Set.Icc (0:ℝ) a, |F t| ≤ C) → ∀ t ∈ Set.Icc (0:ℝ) b, |T F t| ≤ D
  tends : ∀ {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ},
    (∀ x, Continuous (f x)) → Continuous g →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop, ∀ t ∈ Set.Icc (0:ℝ) a, |f x t| ≤ C) →
    (∀ t ∈ Set.Ioc (0:ℝ) a, Tendsto (fun x => f x t) atTop (𝓝 (g t))) →
    ∀ t ∈ Set.Ioc (0:ℝ) b, Tendsto (fun x => T (f x) t) atTop (𝓝 (T g t))

lemma Acts.id (a : ℝ) : Acts a a (fun F => F) where
  cont := fun h => h
  sub := fun _ _ => rfl
  mul := fun _ _ => rfl
  bound := fun C h => ⟨C,h,fun _ hh => hh⟩
  tends := fun _ _ _ h => h

lemma Acts.comp (ht : Acts a b T) (hu : Acts b c U) : Acts a c (fun F => U (T F)) where
  cont := fun h => hu.cont (ht.cont h)
  sub := by
    intro F G hf hg
    rw [ht.sub hf hg,hu.sub (ht.cont hf) (ht.cont hg)]
  mul := by
    intro F y
    rw [ht.mul,hu.mul]
  bound := by
    intro C hc
    obtain ⟨D,hd,h⟩ := ht.bound C hc
    obtain ⟨E,he,g⟩ := hu.bound D hd
    exact ⟨E,he,fun F hf => g _ (h _ hf)⟩
  tends := by
    intro f g hf hg hb hlim
    refine hu.tends (fun x => ht.cont (hf x)) (ht.cont hg) ?_ (ht.tends hf hg hb hlim)
    obtain ⟨C,hc,h⟩ := hb
    obtain ⟨D,hd,hd'⟩ := ht.bound C hc
    exact ⟨D,hd,h.mono fun x hx => hd' _ hx⟩
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
variable {T U : (ℝ → ℝ) → ℝ → ℝ} {S : ℝ}

def integrate (z : ℝ) (F : ℝ → ℝ) (t : ℝ) := z * ∫ u in (0:ℝ)..t, F u

lemma integrate_acts (a z : ℝ) : Acts a a (integrate z) where
  cont := fun hf => continuous_const.mul (intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable _ _) _)
  sub := by
    intro F G hf hg
    funext t
    unfold integrate
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      mul_sub]
  mul := by
    intro F y
    funext t
    unfold integrate
    rw [intervalIntegral.integral_mul_const,mul_assoc]
  bound := by
    intro C hc
    refine ⟨|z| * (C * |a|),by positivity,?_⟩
    intro F hf t ht
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=F) (a:=0) (b:=t) (C:=C) (by
        intro v hv
        rw [Set.uIoc_of_le ht.1] at hv
        rw [Real.norm_eq_abs]
        exact hf _ ⟨hv.1.le,hv.2.trans ht.2⟩)
    rw [sub_zero,abs_of_nonneg ht.1,Real.norm_eq_abs] at hu
    rw [integrate,abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
      (ht.2.trans (le_abs_self a)) hc)) (abs_nonneg _)
  tends := by
    intro f g hf _ hb hlim t ht
    obtain ⟨C,hc,h⟩ := hb
    refine Tendsto.const_mul z ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall (fun x => (hf x).aestronglyMeasurable)) ?_
      intervalIntegrable_const ?_
    · filter_upwards [h] with x hx
      refine Eventually.of_forall fun u hu => ?_
      rw [Set.uIoc_of_le ht.1.le] at hu
      rw [Real.norm_eq_abs]
      exact hx _ ⟨hu.1.le,hu.2.trans ht.2⟩
    refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le ht.1.le] at hu
    exact hlim _ ⟨hu.1,hu.2.trans ht.2⟩

lemma clip_acts (ha : 0 < a) : Acts a 1 (clip a) where
  cont := clip_cont a
  sub := fun _ _ => rfl
  mul := fun _ _ => rfl
  bound := fun C h => ⟨C,h,fun _ hh t ht => hh _ ⟨clip_nn ha.le ht.1,min_le_right t a⟩⟩
  tends := fun _ _ _ h t ht => h _ ⟨lt_min ht.1 ha,min_le_right t a⟩
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
variable {T U : (ℝ → ℝ) → ℝ → ℝ} {S : ℝ}

lemma Acts.const_mul (h : Acts a b T) (y : ℝ) (F : ℝ → ℝ) :
    T (fun t => y * F t) = fun t => y * T F t := by
  simp_rw [mul_comm y,h.mul]

lemma Acts.zero (h : Acts a b T) : T (fun _ => 0) = fun _ => 0 := by
  simpa using h.mul (fun _ => 0) 0

lemma Acts.add (h : Acts a b T) (hf : Continuous F) (hg : Continuous G) :
    T (fun t => F t + G t) = fun t => T F t + T G t := by
  have e := h.sub hf (show Continuous (fun u => G u * (-1)) from hg.mul continuous_const)
  rw [h.mul] at e
  simpa using e

lemma Acts.sum (h : Acts a b T) (P : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Continuous (f n)) :
    T (fun t => ∑ n ∈ P, f n t) = fun t => ∑ n ∈ P, T (f n) t := by
  induction P using Finset.induction_on with
  | empty => simp only [sum_empty,h.zero]
  | @insert n P hn ih =>
    simp only [sum_insert hn]
    rw [h.add (hf n) (continuous_finsetSum _ (fun m _ => hf m)),ih]

lemma lift_acts (a : ℝ) (k : ℕ) : Acts a a (fun F => lift F k) := by
  induction k with
  | zero => exact Acts.id a
  | succ k ih => exact ih.comp (integrate_acts a (k+4))

def op (R : ℝ) (k : ℕ) (F : ℝ → ℝ) :=
  lift (clip R (integrate 3 (integrate 2 F))) k

lemma op_acts (hR : 0 < R) (k : ℕ) : Acts R 1 (op R k) :=
  (((integrate_acts R 2).comp (integrate_acts R 3)).comp (clip_acts hR)).comp (lift_acts 1 k)

lemma op_curve (R : ℝ) (k x n : ℕ) :
    op R k (curve x n 1) 1 = short R k x n := by
  have h2 : integrate 2 (curve x n 1) = curve x n 2 := by
    funext t
    have e := curve_next (by decide : 0 < 1) x n t
    norm_num at e
    exact e.symm
  have h3 : integrate 3 (curve x n 2) = curve x n 3 := by
    funext t
    have e := curve_next (by decide : 0 < 2) x n t
    norm_num at e
    exact e.symm
  rw [op,h2,h3,short]
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
variable {T U : (ℝ → ℝ) → ℝ → ℝ} {S : ℝ}

lemma twice_linear : integrate 2 (fun u => u) = fun u => u^2 := by
  funext u
  rw [integrate,integral_id]
  ring

lemma op_linear (R : ℝ) (k : ℕ) :
    op R k (fun u => u) 1 = mainB R k := by
  have e : integrate 3 (fun u => u^2) = fun u => u^3 := by
    funext u
    rw [integrate,integral_pow]
    norm_num
    ring
  rw [op,twice_linear,e,mainB]

lemma op_one (R : ℝ) (k : ℕ) :
    op R k (fun _ => 1) 1 = mainA R k := by
  have e : integrate 3 (integrate 2 (fun _ => 1)) = fun u => 3*u^2 := by
    funext u
    simp only [integrate,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [op,e,mainA]

lemma op_affine (hR : 0 < R) (k : ℕ) (a b c : ℝ) :
    op R k (fun u => (a - b*u)*c) 1 = (a*mainA R k - b*mainB R k)*c := by
  have h := op_acts hR k
  have e : op R k (fun _ => a) 1 = a*mainA R k := by
    simpa only [mul_one,op_one] using congrFun (h.const_mul a (fun _ => 1)) 1
  rw [h.mul,h.sub (F:=fun _ => a) (G:=fun u => b*u) continuous_const (by fun_prop),
    h.const_mul]
  simp only [op_linear,e]
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (composites)

/-- A single column of the centered sum. -/

def column (x : ℕ) (g : ℕ → ℕ) (w : ℕ → ℝ) (z t : ℝ) :=
  (Real.log x)^2 / x * (∑ n ∈ composites x, curve x (g n) 1 t * w n) - t*z

lemma column_cont (x : ℕ) (g : ℕ → ℕ) (w : ℕ → ℝ) (z : ℝ) :
    Continuous (column x g w z) := by
  unfold column
  exact (continuous_const.mul (continuous_finsetSum _ (fun n _ =>
    (curve_cont ..).mul continuous_const))).sub (continuous_id'.mul continuous_const)

lemma op_column (hR : 0 < R) (k x : ℕ) (g : ℕ → ℕ) (w : ℕ → ℝ) (z : ℝ) :
    op R k (column x g w z) 1 =
      (Real.log x)^2 / x * (∑ n ∈ composites x, short R k x (g n) * w n) - mainB R k*z := by
  let f : ℕ → ℝ → ℝ := fun n t => curve x (g n) 1 t * w n
  have hf : ∀ n, Continuous (f n) := fun n => (curve_cont ..).mul continuous_const
  have hs := continuous_finsetSum (composites x) (fun n _ => hf n)
  have h := op_acts hR k
  have hm : ∀ n : ℕ, op R k (f n) 1 = short R k x (g n)*w n := by
    intro n
    unfold f
    rw [h.mul]
    simp only [op_curve]
  change op R k (fun t => (Real.log x)^2 / x * (∑ n ∈ composites x, f n t) - t*z) 1 = _
  rw [h.sub (F:=fun t => (Real.log x)^2 / x * (∑ n ∈ composites x, f n t))
      (G:=fun t => t*z) (continuous_const.mul hs) (by fun_prop),
    h.mul (fun t => t) z,h.const_mul,h.sum _ _ hf]
  simp only [hm,op_linear]
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (scaled)

def stage (R : ℝ) (k x : ℕ) :=
  column x (fun n => n+2) (short R k x) (mainB R k*scaled x)

lemma kernel_column (x : ℕ) (t : ℝ) :
    (fun s => kernel x s t) =
      column x id (fun n => curve x (n+2) 1 t) (t*scaled x) := by
  funext s
  rw [kernel,column,mul_assoc s]
  rfl

lemma op_first (hR : 0 < R) (k x : ℕ) (t : ℝ) :
    op R k (fun s => kernel x s t) 1 = stage R k x t := by
  rw [kernel_column,op_column hR,stage,column]
  simp only [id_eq,mul_comm (curve x _ 1 t)]
  ring

lemma op_second (hR : 0 < R) (k x : ℕ) :
    op R k (stage R k x) 1 = proxy R k x - mainB R k * mainB R k * scaled x := by
  rw [stage,op_column hR,proxy]
  simp only [mul_comm (short R k x (_+2)),mul_assoc]

lemma stage_bound (hR : 0 < R) (hR' : R < 1/2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ t ∈ Set.Icc (0:ℝ) R, |stage R k x t| ≤ C := by
  obtain ⟨B,hB,h⟩ := kernel_uniform hR'
  obtain ⟨C,hC,h'⟩ := (op_acts hR k).bound B hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro t ht
  rw [←op_first hR]
  exact h' _ (fun u hu => hx u hu t ht) _ ⟨zero_le_one,le_rfl⟩
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinMain (singular)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (scaled)
open TwinMain (singular)

theorem stage_limit (hR : 0 < R) (hR' : R < 1/2) (k : ℕ) (ht : t ∈ Set.Ioc (0:ℝ) R) :
    Tendsto (fun x : ℕ => stage R k x t) atTop
      (𝓝 (((mainA R k - mainB R k) - mainA R k*t)*singular)) := by
  have a : ∀ x : ℕ, Continuous (fun s => kernel x s t) := fun x => by
    rw [kernel_column]
    exact column_cont ..
  have b : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ s ∈ Set.Icc (0:ℝ) R, |kernel x s t| ≤ C := by
    obtain ⟨C,hC,h⟩ := kernel_uniform hR'
    exact ⟨C,hC,h.mono fun _ hx s hs => hx s hs t ⟨ht.1.le,ht.2⟩⟩
  have c : ∀ s ∈ Set.Ioc (0:ℝ) R, Tendsto (fun x : ℕ => kernel x s t)
      atTop (𝓝 (((1-t)-1*s)*singular)) := by
    intro s hs
    rw [show 1-t-1*s = 1-s-t by ring]
    exact kernel_limit hs.1 ht.1 (hs.2.trans_lt hR') (ht.2.trans_lt hR')
  have u := (op_acts hR k).tends (f:=fun x s => kernel x s t)
    (g:=fun s => ((1-t)-1*s)*singular) a (by fun_prop) b c 1 ⟨zero_lt_one,le_rfl⟩
  simp only [op_first hR,op_affine hR] at u
  convert u using 2
  ring

theorem proxy_limit (hR : 0 < R) (hR' : R < 1/2) (k : ℕ) :
    Tendsto (fun x : ℕ => proxy R k x - expect R k singular (scaled x)) atTop (𝓝 0) := by
  have h := (op_acts hR k).tends (f:=stage R k)
    (g:=fun t => (mainA R k-mainB R k-mainA R k*t)*singular)
    (fun _ => column_cont ..) (by fun_prop) (stage_bound hR hR' k)
    (fun _ ht => stage_limit hR hR' k ht) 1 ⟨zero_lt_one,le_rfl⟩
  simp only [op_affine hR,op_second hR] at h
  have ht := h.sub_const (((mainA R k-mainB R k)*mainA R k-mainA R k*mainB R k)*singular)
  rw [sub_self] at ht
  refine ht.congr fun x => ?_
  unfold expect
  ring
end
end TwinHigh
end

section
namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinMain (singular)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinDual (scaled)
open TwinMain (singular)

lemma lift_order (hf : Continuous F) (hg : Continuous G)
    (h : ∀ t, 0 ≤ t → F t ≤ G t) (k : ℕ) (ht : 0 ≤ t) : lift F k t ≤ lift G k t := by
  induction k generalizing t with
  | zero => exact h t ht
  | succ k ih =>
    rw [lift,lift]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
      ((lift_cont hf k).intervalIntegrable _ _) ((lift_cont hg k).intervalIntegrable _ _)
      (fun _ hi => ih hi.1)) (by positivity)

lemma mainB_unit (hs : 0 ≤ s) (k : ℕ) : 0 ≤ mainB s k ∧ mainB s k ≤ 1 := by
  have hf : Continuous (fun u : ℝ => u^3) := by fun_prop
  have ht : lift (fun _ => 0) k 1 = 0 :=
    lift_zero (s:=1) (fun _ _ => rfl) k ⟨zero_le_one,le_rfl⟩
  constructor
  · rw [←ht,mainB]
    exact lift_order continuous_const (clip_cont s hf)
      (fun u hu => pow_nonneg (clip_nn hs hu) _) k zero_le_one
  have h := lift_order (clip_cont s hf) hf
    (fun u hu => pow_le_pow_left₀ (clip_nn hs hu) (min_le_left _ _) 3) k zero_le_one
  simpa only [modelB,one_pow,mainB] using h

lemma third_limit : Tendsto (fun k : ℕ => err (1/3) k) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 6
    (by norm_num : |(1-1/3:ℝ)| < 1)).comp (tendsto_add_atTop_nat 1)
  have he := h.const_mul (3/2)
  rw [mul_zero] at he
  refine he.congr fun k => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,err,growth]
  ring

lemma short_upper (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
      proxy (1/3) k x ≤ center (k+3) singular + scaled x + ε := by
  have he := third_limit.const_mul (60 * |singular|)
  rw [mul_zero] at he
  filter_upwards [he.eventually_le_const (half_pos hε)] with k hk
  have hs : (0:ℝ) < 1/3 := by norm_num
  have hm := (abs_le.mp (main_close hs.le (by norm_num) k singular 0)).2
  simp only [abs_zero,mul_zero,add_zero] at hm
  obtain ⟨hb,hu⟩ := mainB_unit hs.le k
  filter_upwards [(proxy_limit hs (by norm_num) k).eventually_le_const (half_pos hε)] with x hx
  have ht : 0 ≤ scaled x := by unfold scaled; positivity
  have hw := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hu) ht
  have hv := mul_le_of_le_one_left ht hu
  unfold expect at hm hx
  linarith only [hk,hm,hx,hw,hv]
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open TwinMain (singular)
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}
open TwinMain (singular)

lemma singular_series : singular = (∑' n : ℕ, (∑ d ∈ n.divisors with Odd d, (μ d:ℝ)*d/d.totient) / (n:ℝ)) := by
  unfold TwinMain.singular
  exact tsum_congr fun n => by
    rw [TwinMain.c,TwinMain.u,coe_mul_zeta_apply,sum_filter]
    rfl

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

lemma public_center (k : ℕ) : center (k+3) singular =
    let S := (∑' n : ℕ, (∑ d ∈ n.divisors with Odd d, (μ d:ℝ)*d/d.totient) / (n:ℝ))
    (((k:ℝ)+3)^2-2*((k:ℝ)+3))*S := by
  rw [center,singular_series]
  push_cast
  rfl
end
end TwinHigh

namespace TwinHigh
open Filter Finset ArithmeticFunction
open scoped Topology Classical ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
variable {P M A B D E : Finset ℕ} {a b d e m n p q x j k i r J : ℕ}
variable {L u v s t y z ε δ C : ℝ}
open MeasureTheory (volume)
variable {F G : ℝ → ℝ} {a b c R : ℝ}

theorem second_step : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2.H2 := by
  intro ε he
  filter_upwards [short_upper he] with k hk
  filter_upwards [hk] with x hx
  rw [short_public,public_center] at hx
  exact hx
end
end TwinHigh
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2.H2 := TwinHigh.second_step
