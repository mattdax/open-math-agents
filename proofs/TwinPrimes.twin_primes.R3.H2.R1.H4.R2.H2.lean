import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2
import Mathlib

-- Credit: @mattdax

/-
# Two mean values from the same square sum

Sum μ(d)/d over odd d up to the cutoff divisible by r, and square.
Expand over integers supported on the prime divisors of 2r. A
summable majorant indexed by 2rh gives the required logarithmic
saving since r and h are recovered from 2rh. Möbius inversion of
coprimality gives the two-divisor average, and Cauchy–Schwarz
gives the sum with denominator φ(d). The error in the lattice
count is at most one per pair of divisors.

The arithmetic estimates use parts of the Hardy–Littlewood Type Ib
tail proof of @Oceanswave, including the Erdos1100QuantPNT module
(Apache-2.0) from the normal-order proof of Erdős 1100.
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
open Finset Real Filter
open scoped ArithmeticFunction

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
section Erdos1100QuantPNT

namespace Erdos1100H1Proof

private abbrev mL:=@mul_le_mul_of_nonneg_left

private abbrev mR:=@mul_le_mul_of_nonneg_right

private abbrev dL:=@div_le_div_of_nonneg_left

private abbrev dR:=@div_le_div_of_nonneg_right

private abbrev pL:=@pow_le_pow_left₀

private noncomputable abbrev vM:=ArithmeticFunction.vonMangoldt

private abbrev nP:=@Nat.pos_of_ne_zero

private abbrev eP:=Real.exp_pos

private abbrev lL:=@Real.log_le_log

private abbrev aE:=Real.add_one_le_exp
section P2
open Complex Real MeasureTheory Filter Topology Set
open scoped FourierTransform

noncomputable def q4 (s:ℂ):ℂ:=
 - deriv riemannZeta₁ s/riemannZeta₁ s

lemma qz {s:ℂ} (hs1:s≠1) (hζ : riemannZeta₁ s≠0) :
  q4 s=- deriv riemannZeta s/riemannZeta s-(s-1)⁻¹:=by
 have ho:s-1≠0:=sub_ne_zero.mpr hs1;have hG:(s-1)⁻¹≠0:=inv_ne_zero ho;rw[q4,riemannZeta_eq_inv_sub_mul hs1,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1];field_simp[hG,hζ];ring

lemma qb {s:ℂ} (hs:1< s.re) :
  q4 s =LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹:=by
 have hs1:s≠1:=(by intro h;rw[h,one_re] at hs;exact lt_irrefl 1 hs);have hζne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs.le;have hζ1ne:riemannZeta₁ s≠0:=(by intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hζne;exact hζne rfl);rw[qz hs1 hζ1ne,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

lemma qi {s:ℂ} (hζ : riemannZeta₁ s≠0) :
  DifferentiableAt ℂ q4 s:=by
 unfold q4;have hd1:Differentiable ℂ riemannZeta₁:=differentiable_riemannZeta₁;have hd2:Differentiable ℂ (deriv riemannZeta₁):=hd1.deriv;exact (hd2.differentiableAt.neg).div hd1.differentiableAt hζ

noncomputable def qh (n:ℕ) (s:ℂ):ℂ:=
 (s-1)⁻¹ * ((n:ℂ)^(1-s)-((n+1:ℕ):ℂ)^(1-s)) -
 (n:ℂ)/s*((n:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s))

lemma qo {x:ℝ} (hx:0< x) (c:ℂ) :
  HasDerivAt (fun t:ℝ=>(t:ℂ)^c) (c*(x:ℂ)^(c-1)) x:=by
 have ho:(x:ℂ)∈slitPlane:=Or.inl (by simp[hx]);have h1:HasDerivAt (fun z:ℂ=>z^c) (c*(x:ℂ)^(c-1)) (x:ℂ):=(by simpa using HasDerivAt.cpow_const (hasDerivAt_id (x:ℂ)) ho (c:=c));simpa using h1.comp_ofReal

lemma v6 (n:ℕ) (hn:1≤ n) (s:ℂ) (hs0:s≠0) (hs1:s≠1) :
  qh n s = ∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
 have hH:1-s≠0:=sub_ne_zero.mpr hs1.symm;have hK : -s≠0:=neg_ne_zero.mpr hs0;let F:ℝ→ ℂ:=fun x =>(x:ℂ)^(1-s)/(1-s)-(n:ℂ)*((x:ℂ)^(-s)/(-s));have hG:∀ x∈Set.uIcc (n:ℝ) ((n+1:ℕ):ℝ),HasDerivAt F (((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) x:=by
  intro x hx;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;have hX:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have hA:HasDerivAt (fun t:ℝ=>(t:ℂ)^(1-s)/(1-s))
    (((1-s)*(x:ℂ)^((1-s)-1))/(1-s)) x:=
   (qo ho (1-s)).div_const (1-s)
  have hB:HasDerivAt (fun t:ℝ=>(n:ℂ)*((t:ℂ)^(-s)/(-s)))
    ((n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s))) x:=
   ((qo ho (-s)).div_const (-s)).const_mul (n:ℂ)
  have hAB:=hA.sub hB;have hY:((1-s)*(x:ℂ)^((1-s)-1))/(1-s) -
    (n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s)) =((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
   rw[mul_div_cancel_left₀ _ hH,mul_div_cancel_left₀ _ hK];have hO:(1-s)-1=-s:=by ring
   have hV : -s-1=-(s+1):=by ring
   rw[hO,hV];have hW:(x:ℂ)*(x:ℂ)^(-(s+1))=(x:ℂ)^(-s):=by
    calc (x:ℂ)*(x:ℂ)^(-(s+1))
        = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-(s+1)):=by rw[Complex.cpow_one]
      _=(x:ℂ)^((1:ℂ)+(-(s+1))):=(Complex.cpow_add _ _ hX).symm
      _=(x:ℂ)^(-s):=by congr 1;ring
   rw[sub_mul,hW]
  rwa[hY] at hAB
 have hZ:IntervalIntegrable
   (fun x:ℝ=>((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) volume (n:ℝ) ((n+1:ℕ):ℝ):=by
  apply ContinuousOn.intervalIntegrable;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;refine ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul ?_).continuousWithinAt;exact (qo ho (-(s+1))).continuousAt
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hG hZ];simp only[F,qh];have hc1:(((n:ℝ):ℂ))=(n:ℂ):=by norm_cast
 have hc2:((((n+1:ℕ):ℝ):ℂ))=((n+1:ℕ):ℂ):=by norm_cast
 rw[hc1,hc2];have h1s:1-s=-(s-1):=by ring
 rw[h1s];field_simp[hs0,sub_ne_zero.mpr hs1];ring

lemma qL (n:ℕ) (hn:1≤ n) (s:ℂ) (hs:0< s.re) (hs1:s≠1) :
  ‖qh n s‖≤(n:ℝ)^(-s.re-1):=by
 have hs0:s≠0:=(by intro h;rw[h,zero_re] at hs;exact lt_irrefl 0 hs);rw[v6 n hn s hs0 hs1];have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
 have hG:∀ x∈Set.uIoc (n:ℝ) ((n+1:ℕ):ℝ),‖((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖≤(n:ℝ)^(-s.re-1):=by
  intro x hx;rw[Set.uIoc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1.le;rw[norm_mul,show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos ho];have hO:|x-(n:ℝ)|≤1:=by
   rw[abs_of_nonneg (sub_nonneg.mpr hx.1.le)];have hx2:x≤(n:ℝ)+1:=by exact_mod_cast hx.2
   linarith
  have hre:(-(s+1)).re=-s.re-1:=by simp;ring
  rw[hre];have hH:x^(-s.re-1)≤(n:ℝ)^(-s.re-1):=by
   have hV : -s.re-1≤0:=by linarith
   exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hV
  calc |x-(n:ℝ)| * x^(-s.re-1)
      ≤ 1*(n:ℝ)^(-s.re-1):=
        mul_le_mul hO hH (Real.rpow_nonneg ho.le _) zero_le_one
    _=(n:ℝ)^(-s.re-1):=one_mul _
 have hK:|((n+1:ℕ):ℝ)-(n:ℝ)| = 1:=(by push_cast;simp)
 calc ‖∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖
     ≤ (n:ℝ)^(-s.re-1)*|((n+1:ℕ):ℝ)-(n:ℝ)|:=
       intervalIntegral.norm_integral_le_of_norm_le_const hG
   _=(n:ℝ)^(-s.re-1):=by rw[hK,mul_one]

lemma jw (n:ℕ) (hn:1≤ n) :
  DifferentiableOn ℂ (qh n) {s:ℂ | 0< s.re∧s≠1}:=by
 intro s hs;have hs0:s≠0:=by intro h;have h1:=hs.1;rw[h,zero_re] at h1;exact lt_irrefl 0 h1
 have hH:s-1≠0:=sub_ne_zero.mpr hs.2;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have ho:((n+1:ℕ):ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hd1:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hG
 have hd2:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) ho
 have hd3:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg hG
 have hd4:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg ho
 have hK:DifferentiableAt ℂ (fun z:ℂ=>(z-1)⁻¹) s:=
  (differentiableAt_id.sub (differentiableAt_const (1:ℂ))).inv hH
 have hA:DifferentiableAt ℂ
   (fun z:ℂ=>(z-1)⁻¹ * ((n:ℂ)^(1-z)-((n+1:ℕ):ℂ)^(1-z))) s:=
  hK.mul (hd1.sub hd2)
 have hB:DifferentiableAt ℂ
   (fun z:ℂ=>(n:ℂ)/z*((n:ℂ)^(-z)-((n+1:ℕ):ℂ)^(-z))) s:=
  ((differentiableAt_const _).div differentiableAt_id hs0).mul (hd3.sub hd4)
 exact (hA.sub hB).differentiableWithinAt

lemma zV (N:ℕ) {α : ℝ} (hα : 1< α) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-α)):=by
 have h1:Summable (fun m:ℕ=>((m:ℝ) ^ α)⁻¹):=Real.summable_nat_rpow_inv.mpr hα;have h2:Summable (fun k:ℕ=>(((k+N:ℕ):ℝ) ^ α)⁻¹):=
  (summable_nat_add_iff N).mpr h1
 refine h2.congr fun k=>?_
 rw[Nat.add_comm k N,Real.rpow_neg (Nat.cast_nonneg _)]

lemma qw (N:ℕ) {σ : ℝ} (hσ : 0< σ) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=by
 refine (zV N (α:=σ + 1) (by linarith)).congr fun k=>?_
 congr 1;ring

lemma zL (N:ℕ) (hN:1≤ N) {σ₀:ℝ} (hσ₀:0< σ₀) :
  DifferentiableOn ℂ (fun s:ℂ=>∑' k:ℕ,qh (N+k) s)
   {s:ℂ | σ₀< s.re∧s≠1}:=by
 have ho:IsOpen {s:ℂ | σ₀< s.re∧s≠1}:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 have hu:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-(σ₀+1))):=
  zV N (by linarith)
 refine differentiableOn_tsum_of_summable_norm hu (fun k=>?_) ho (fun k w hw=>?_)
 · exact (jw (N+k) (by omega)).mono (fun z hz=>⟨hσ₀.trans hz.1,hz.2⟩)
 ·
  calc ‖qh (N+k) w‖
      ≤ ((N+k:ℕ):ℝ)^(-w.re-1):=
        qL (N+k) (by omega) w (hσ₀.trans hw.1) hw.2
    _≤((N+k:ℕ):ℝ)^(-(σ₀+1)):=by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast (by omega:1≤ N+k)
        · linarith[hw.1]

lemma vy (N M:ℕ) (s:ℂ) :
  ∑ k∈Finset.range M,qh (N+k) s =(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
 induction M with
 | zero =>
  simp
 | succ M ih =>
  rw[Finset.sum_range_succ,ih,Finset.sum_range_succ];simp only[qh];have hG:N+(M+1)=N+M+1:=by omega
  rw[hG];have ho:(((N+M+1:ℕ):ℂ)-1)=((N+M:ℕ):ℂ):=by push_cast;ring
  rw[ho];ring

lemma zv {N:ℕ} {w:ℂ} (hw:w.re<0) :
  Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^w) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have h1:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)^w.re) atTop (𝓝 0):=by
  have ht:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)) atTop atTop:=by
   have:(fun M:ℕ=>((N+M:ℕ):ℝ))=(fun M:ℕ=>(N:ℝ)+(M:ℝ)):=by ext M;push_cast;rfl
   rw[this];exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp ht |>.congr fun M=>by
   simp[neg_neg]
 refine h1.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with M hM
 have ho:(0:ℝ)<((N+M:ℕ):ℝ):=by positivity
 rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho]

lemma zj (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:1< s.re) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 have hs0:s≠0:=by intro h;rw[h,zero_re] at hs;linarith
 have hs1:s≠1:=by intro h;rw[h,one_re] at hs;linarith
 have h05:s-1≠0:=sub_ne_zero.mpr hs1;have h00:Summable (fun k:ℕ=>qh (N+k) s):=by
  refine Summable.of_norm_bounded (qw N (by linarith)) ?_
  intro k;exact qL (N+k) (by omega) s (by linarith) hs1
 have ho:Summable (fun n:ℕ=>(n:ℂ)^(-s)):=by
  have h1:Summable (fun n:ℕ=>1/(n:ℂ)^s):=
   (Complex.summable_one_div_nat_cpow).mpr hs
  refine h1.congr fun n=>?_
  rw[one_div,Complex.cpow_neg]
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℂ)^(-s)):=by
  have:=(summable_nat_add_iff N).mpr ho
  refine this.congr fun k=>by rw[Nat.add_comm]
 have hG:Tendsto (fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s)
   atTop (𝓝 (∑' k:ℕ,qh (N+k) s)):=h00.hasSum.tendsto_sum_nat
 have hV:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)) atTop (𝓝 0):=
  zv (by simp;linarith)
 have h02:Tendsto (fun M:ℕ=>(((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s))
   atTop (𝓝 0):=by
  have hB:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(-s)) atTop (𝓝 0):=
   zv (by simp;linarith)
  have hY:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)-((N+M:ℕ):ℂ)^(-s))
    atTop (𝓝 (0-0)):=hV.sub hB
  rw[sub_zero] at hY;refine hY.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hne:((N+M:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[sub_mul,one_mul];congr 1
  calc ((N+M:ℕ):ℂ)^(1-s)
      = ((N+M:ℕ):ℂ)^((1:ℂ)+(-s)):=by rw[sub_eq_add_neg]
    _=((N+M:ℕ):ℂ)^(1:ℂ)*((N+M:ℕ):ℂ)^(-s):=Complex.cpow_add _ _ hne
    _=((N+M:ℕ):ℂ)*((N+M:ℕ):ℂ)^(-s):=by rw[Complex.cpow_one]
 have hX:Tendsto (fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)))
   atTop (𝓝 ((s-1)⁻¹ * ((N:ℂ)^(1-s)-0) -
    s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))-0))):=by
  refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub hV)).sub ?_
  exact tendsto_const_nhds.mul
   ((tendsto_const_nhds.add hW.hasSum.tendsto_sum_nat).sub h02)
 have hZ:∑' k:ℕ,qh (N+k) s =(s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s)):=by
  have h03:(fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s) =fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
     s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
      (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
   ext M;exact vy N M s
  rw[h03] at hG;have h06:=tendsto_nhds_unique hG hX;simpa only [sub_zero] using h06
 have hH:riemannZeta s =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s)) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  rw[zeta_eq_tsum_one_div_nat_cpow hs];have hEq:(∑' n:ℕ,1/(n:ℂ)^s) = ∑' n:ℕ,(n:ℂ)^(-s):=by congr 1;ext n;rw[one_div,Complex.cpow_neg]
  rw[hEq,← ho.sum_add_tsum_nat_add N];have h0:((0:ℕ):ℂ)^(-s)=0:=by rw[Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  have h04:∑ n∈Finset.range N,(n:ℂ)^(-s) =∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s):=by
   have hK:Finset.range N=insert 0 (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega);rw[hK,Finset.sum_insert (by simp),h0,zero_add]
  rw[h04];congr 1;congr 1;ext k;rw[Nat.add_comm]
 have hO:∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s) =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s))+(N:ℂ)^(-s):=by
  have hK:Finset.Icc 1 N=insert N (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[hK,Finset.sum_insert (by simp;omega),add_comm]
 have h08:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h07:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
  calc (N:ℂ)*(N:ℂ)^(-s)
      = (N:ℂ)^(1:ℂ)*(N:ℂ)^(-s):=by rw[Complex.cpow_one]
    _=(N:ℂ)^((1:ℂ)+(-s)):=(Complex.cpow_add _ _ h08).symm
    _=(N:ℂ)^(1-s):=by rw[sub_eq_add_neg]
 rw[hH,hO,hZ];have h1:s*((s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))) =s*(s-1)⁻¹ * (N:ℂ)^(1-s)-((N:ℂ)-1)*(N:ℂ)^(-s) -
    ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  field_simp[hs0,h05];ring
 rw[h1];have h2:(N:ℂ)^(1-s)/(s-1)-s*(s-1)⁻¹ * (N:ℂ)^(1-s) =-(N:ℂ)^(1-s):=by field_simp[h05];ring
 have h3:((N:ℂ)-1)*(N:ℂ)^(-s)=(N:ℂ)^(1-s)-(N:ℂ)^(-s):=(by rw[sub_mul,one_mul,h07]);rw[h3]
 linear_combination -h2

lemma ze {σ₀:ℝ} (hσ₀ : σ₀<1) :
  IsPreconnected {s:ℂ | σ₀< s.re∧s≠1}:=by
 let U:Set ℂ:={s:ℂ | σ₀< s.re∧s≠1}
 have hpc:IsPathConnected U:=by
  refine ⟨(2:ℂ),⟨by simp;linarith,by norm_num⟩,?_⟩;intro z hz;have ho:∀ a b:ℂ,a∈U→ b∈U → (∀ t:ℝ,0≤ t→ t≤1→(1-t) • a+t • b∈U)→ JoinedIn U a b:=by intro a b ha hb hseg;refine ⟨⟨⟨fun t=>(1-(t:ℝ)) • a+(t:ℝ) • b,by fun_prop⟩,by simp,by simp⟩,fun t=>hseg t t.2.1 t.2.2⟩
  by_cases hzim:z.im=0
  ·
   let w:ℂ:=z+I
   have hw:w∈U:=⟨by simp[w,hz.1],by
    intro h;have:=congr_arg Complex.im h;simp[w,hzim] at this⟩
   have h1:JoinedIn U z w:=by
    refine ho z w hz hw fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have:((1-t) • z+t • w).re=z.re:=by simp[w];ring
     rw[this];exact hz.1
    ·
     intro h
     have hre:z.re=1:=by
      have:=congr_arg Complex.re h
      simp[w] at this;linarith
     have him:t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;exact this
     exact hz.2 (Complex.ext hre hzim)
   have h2:JoinedIn U w (2:ℂ):=by
    refine ho w (2:ℂ) hw ⟨by simp;linarith,by norm_num⟩ fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have hre:((1-t) • w+t • (2:ℂ)).re=(1-t)*z.re+t*2:=by
      simp[w]
     rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht0 with rfl | htpos
     · linarith
     · nlinarith
    ·
     intro h
     have him:1-t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;linarith
     have hG:t=1:=by linarith
     have hre:=congr_arg Complex.re h;simp[w,hG] at hre
   exact h2.symm.trans h1.symm
  ·
   refine ho (2:ℂ) z ⟨by simp;linarith,by norm_num⟩ hz fun t ht0 ht1=>?_
   refine ⟨?_,?_⟩
   ·
    have hre:((1-t) • (2:ℂ)+t • z).re=(1-t)*2+t*z.re:=by simp
    rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht1 with rfl | htlt
    · linarith
    · nlinarith
   ·
    intro h
    have him:=congr_arg Complex.im h;simp only[add_im,real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,im_ofNat,mul_zero,add_zero,zero_add,one_im,mul_eq_zero] at him;have hH:t=0:=him.resolve_right hzim;have hre:=congr_arg Complex.re h;simp[hH] at hre
 exact hpc.isConnected.isPreconnected

lemma zG (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:0< s.re) (hs1:s≠1) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 let σ₀:ℝ:=min (s.re/2) (1/2);have hσ₀_pos:0< σ₀:=lt_min (half_pos hs) (by norm_num);have hσ₀_lt1 : σ₀<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num);have hK:s∈{z:ℂ | σ₀< z.re∧z≠1}:=
  ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs),hs1⟩
 let U:Set ℂ:={z:ℂ | σ₀< z.re∧z≠1}
 have ho:IsOpen U:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 let rhs:ℂ→ ℂ:=fun z =>(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) +(N:ℂ)^(1-z)/(z-1) -
  z * ∑' k:ℕ,qh (N+k) z
 have hO:AnalyticOnNhd ℂ riemannZeta U:=
  (differentiableOn_riemannZeta.mono (fun z hz=>hz.2)).analyticOnNhd ho
 have hV:AnalyticOnNhd ℂ rhs U:=by
  refine DifferentiableOn.analyticOnNhd ?_ ho;have h1:DifferentiableOn ℂ (fun z:ℂ=>∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) U:=by
   refine DifferentiableOn.fun_sum fun n hn=>?_
   intro z _;have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);exact ((differentiableAt_const _).cpow differentiableAt_id.neg hG).differentiableWithinAt
  have h2:DifferentiableOn ℂ (fun z:ℂ=>(N:ℂ)^(1-z)/(z-1)) U:=by
   intro z hz;have hH:(N:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hdN:DifferentiableAt ℂ (fun w:ℂ=>(N:ℂ)^(1-w)) z:=
    (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hH
   exact (hdN.div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have h3:DifferentiableOn ℂ (fun z:ℂ=>z * ∑' k:ℕ,qh (N+k) z) U:=
   differentiableOn_id.mul (zL N hN hσ₀_pos)
  exact (h1.add h2).sub h3
 have heq:EqOn riemannZeta rhs U:=by
  refine hO.eqOn_of_preconnected_of_eventuallyEq hV
   (ze hσ₀_lt1)
   (show (2:ℂ)∈U from ⟨by simp;linarith,by norm_num⟩) ?_
  refine eventuallyEq_of_mem
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp:(1:ℝ)<(2:ℂ).re))
   fun z hz=>zj N hN hz
 exact heq hK

lemma jg (N:ℕ) (hN:1≤ N) {σ : ℝ} (hσ : 0< σ) :
  ∑' k:ℕ,((N+k:ℕ):ℝ)^(-σ - 1)≤(1+1 / σ)*(N:ℝ)^(-σ):=by
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=
  qw N hσ
 have hO:∀ k:ℕ,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
  intro k;have hG:(0:ℝ)<((N+k:ℕ):ℝ):=by positivity
  have hle:((N+k:ℕ):ℝ)≤((N+(k+1):ℕ):ℝ):=by push_cast;linarith
  have hX:∫ x:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),x^(-σ - 1) =(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
   let F:ℝ→ ℝ:=fun x=>-(1 / σ)*x^(-σ);have hd:∀ x∈Set.uIcc ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ),HasDerivAt F (x^(-σ - 1)) x:=by
    intro x hx;rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;have h1:=(Real.hasDerivAt_rpow_const (Or.inl ho.ne') (p:=-σ)).const_mul (-(1 / σ));have hY : -(1 / σ)*(-σ * x^(-σ - 1))=x^(-σ - 1):=by field_simp[hσ.ne']
    rwa[hY] at h1
   have hi:IntervalIntegrable (fun x:ℝ=>x^(-σ - 1)) volume
     ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ):=by
    apply ContinuousOn.intervalIntegrable;rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi];simp only[F];ring
  rw[← hX];have hH:((N+(k+1):ℕ):ℝ)^(-σ - 1) =∫ _:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),((N+(k+1):ℕ):ℝ)^(-σ - 1):=by
   rw[intervalIntegral.integral_const];have hZ:((N+(k+1):ℕ):ℝ)-((N+k:ℕ):ℝ)=1:=by push_cast;ring
   rw[hZ,one_smul]
  rw[hH];refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ ?_
  ·
   apply ContinuousOn.intervalIntegrable
   rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
  ·
   intro x hx
   have ho:0< x:=lt_of_lt_of_le hG hx.1;exact Real.rpow_le_rpow_of_nonpos ho hx.2 (by linarith)
 have hV:∀ M:ℕ,∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) ≤ (1+1 / σ)*(N:ℝ)^(-σ):=by
  intro M;have h00:∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)) =(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=by
   induction M with
   | zero=>simp
   | succ m ih =>
    rw[Finset.sum_range_succ,ih];ring
  have hK:∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) =(N:ℝ)^(-σ - 1) + ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1):=(by rw[Finset.sum_range_succ'];simp[add_comm]);rw[hK];have h2:∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(N:ℝ)^(-σ):=by
   calc ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1)
       ≤ ∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=
         Finset.sum_le_sum fun k _=>hO k
     _=(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=h00
     _≤(1 / σ)*(N:ℝ)^(-σ):=by
         have hnn:0≤((N+M:ℕ):ℝ)^(-σ):=Real.rpow_nonneg (Nat.cast_nonneg _) _;have h1σ : 0≤1 / σ:=by positivity
         nlinarith
  have h02:(N:ℝ)^(-σ - 1)≤(N:ℝ)^(-σ):=
   Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  linarith
 exact le_of_tendsto (hW.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  (Eventually.of_forall hV)

lemma jR {x:ℝ} (hx0:0< x) (hx1:x≤1) :
  ‖riemannZeta (1+(x:ℂ))‖≤6/x:=by
 have hre:(1+(x:ℂ)).re=1+x:=by simp
 have hG:0<(1+(x:ℂ)).re:=by rw[hre];linarith
 have hs1:(1+(x:ℂ))≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);rw[zG 1 le_rfl hG hs1];have hW:Summable (fun k:ℕ=>((1+k:ℕ):ℝ)^(-(1+x)-1)):=
  qw 1 (by linarith)
 have hH : ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
  have ho:Summable (fun k:ℕ=>‖qh (1+k) (1+(x:ℂ))‖):=by
   refine hW.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_)
   have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
   rwa[hre] at this
  calc ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖
      ≤ ∑' k:ℕ,‖qh (1+k) (1+(x:ℂ))‖:=norm_tsum_le_tsum_norm ho
    _≤∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
        refine Summable.tsum_le_tsum (fun k=>?_) ho hW
        have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
        rwa[hre] at this
 have hX:∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1)≤2:=by
  have h1:=jg 1 le_rfl (show 0<1+x by linarith);simp only[Nat.cast_one,Real.one_rpow,mul_one] at h1;have h2:1/(1+x)≤1:=(by rw[div_le_one (by linarith)];linarith);linarith
 have hK : ‖(1:ℂ)+(x:ℂ)‖≤2:=(by rw[← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith);have hO:(∑ n∈Finset.Icc (1:ℕ) 1,(n:ℂ)^(-(1+(x:ℂ))))=1:=by simp
 have hV : ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ = 1/x:=(by simp only[Nat.cast_one,Complex.one_cpow,add_sub_cancel_left,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]);rw[hO];have hY : ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1) -
   (1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by
  calc _≤ ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖(1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=norm_sub_le _ _
    _≤(‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖) +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 rw[norm_one,hV] at hY;have hZ : ‖(1:ℂ)+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖≤4:=by
  calc _≤2*2:=mul_le_mul hK (hH.trans hX) (norm_nonneg _) (by norm_num)
    _=4:=by norm_num
 have h5:(5:ℝ)≤5/x:=(by rw[le_div_iff₀ hx0];linarith);linarith[show 1/x+5/x=6/x by ring]

lemma zZ (N:ℕ) (hN:1≤ N) :
  ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
 induction N with
 | zero=>omega
 | succ m ih =>
  cases m with
  | zero=>simp
  | succ k =>
   have hkm:1≤ k+1:=by omega
   have ho:Finset.Icc 1 (k+2)=insert (k+2) (Finset.Icc 1 (k+1)):=(by ext x;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[ho,Finset.sum_insert (by simp)];have hG:(1:ℝ)/((k+2:ℕ):ℝ) ≤ Real.log ((k+2:ℕ):ℝ)-Real.log ((k+1:ℕ):ℝ):=by
    have hp1:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
    have hp2:(0:ℝ)<((k+2:ℕ):ℝ):=by positivity
    rw[← Real.log_div hp2.ne' hp1.ne'];have h1:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)) ≤ Real.log (((k+2:ℕ):ℝ)/((k+1:ℕ):ℝ)):=by
     have:=Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
     rwa[inv_div] at this
    have h2:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ))=1/((k+2:ℕ):ℝ):=(by push_cast;field_simp;ring);linarith
   linarith[ih hkm]

lemma qK:(3:ℝ)/2≤ Real.log 6:=by
 rw[Real.le_log_iff_exp_le (by norm_num)];have he:Real.exp 1≤(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp ((3:ℝ)/2)^2=Real.exp 1^3:=(by rw[← Real.exp_nat_mul,← Real.exp_nat_mul];congr 1;norm_num);have hle:Real.exp ((3:ℝ)/2)^2≤6^2:=by
  rw[hsq];have he0:0≤ Real.exp 1:=(eP 1).le
  calc Real.exp 1^3≤((272:ℝ)/100)^3:=by gcongr
    _≤6^2:=by norm_num
 nlinarith[eP ((3:ℝ)/2)]

lemma zB:(2:ℝ)< Real.log 8:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)];have he:Real.exp 1<(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=(by rw[← Real.exp_add];congr 1;norm_num);rw[hsq];nlinarith[eP 1]

lemma jm {s:ℂ} (ht:3≤|s.im|)
  (hre_lo:1-1/Real.log (|s.im| + 3)≤ s.re) (hre_hi:s.re≤2) :
  ‖riemannZeta s‖≤60*Real.log (|s.im| + 3):=by
 have h08:(3:ℝ)/2≤ Real.log (|s.im| + 3):=
  qK.trans (lL (by norm_num) (by linarith))
 have hV:0< Real.log (|s.im| + 3):=by linarith
 have h09:(1:ℝ)/3≤ s.re:=by
  have:1/Real.log (|s.im| + 3)≤2/3:=by rw[div_le_div_iff₀ hV (by norm_num)];linarith
  linarith
 have hG:0< s.re:=by linarith
 have hs1:s≠1:=(by intro h;rw[h,one_im,abs_zero] at ht;linarith);let N:ℕ:=Nat.floor |s.im|;have h03:3≤ N:=Nat.le_floor (by exact_mod_cast ht);have hK:1≤ N:=by omega
 have h0c:(N:ℝ)≤|s.im|:=Nat.floor_le (abs_nonneg _);have h0d:|s.im| < (N:ℝ)+1:=Nat.lt_floor_add_one |s.im|
 have ho:(0:ℝ)<(N:ℝ):=by positivity
 have hW:∀ n:ℕ,1≤ n→ n≤ N→(n:ℝ)^(1-s.re)≤3:=by
  intro n hn1 hnN;have hH:(0:ℝ)<(n:ℝ):=by positivity
  rw[Real.rpow_def_of_pos hH];have h04:Real.log (n:ℝ)≤ Real.log (|s.im| + 3):=
   lL hH (by
    have:(n:ℝ)≤(N:ℝ):=by exact_mod_cast hnN
    linarith)
  have hY:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1);have hZ:Real.log (n:ℝ)*(1-s.re)≤1:=by
   have h1:1-s.re≤1/Real.log (|s.im| + 3):=by linarith
   calc Real.log (n:ℝ)*(1-s.re)
       ≤ Real.log (n:ℝ)*(1/Real.log (|s.im| + 3)):=
         mL h1 hY
     _≤ Real.log (|s.im| + 3)*(1/Real.log (|s.im| + 3)):=
         mR h04 (by positivity)
     _=1:=mul_one_div_cancel hV.ne'
  calc Real.exp (Real.log (n:ℝ)*(1-s.re))
      ≤ Real.exp 1:=Real.exp_le_exp.mpr hZ
    _≤3:=by linarith[Real.exp_one_lt_d9]
 rw[zG N hK hG hs1];have h0e : ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s‖ ≤ ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ +‖(N:ℂ)^(1-s)/(s-1)‖ +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by
  calc _≤ ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1)‖ +‖s * ∑' k:ℕ,qh (N+k) s‖:=norm_sub_le _ _
    _≤(‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ + ‖(N:ℂ)^(1-s)/(s-1)‖) +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 have hT1 : ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖≤5*Real.log (|s.im| + 3):=by
  have h05:Real.log (N:ℝ)≤ Real.log (|s.im| + 3):=
   lL ho (by linarith)
  calc ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖
      ≤ ∑ n∈Finset.Icc 1 N,‖(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _≤∑ n∈Finset.Icc 1 N,3*((1:ℝ)/(n:ℝ)):=by
        refine Finset.sum_le_sum fun n hn=>?_
        have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnN:n≤ N:=(Finset.mem_Icc.mp hn).2;have hH:(0:ℝ)<(n:ℝ):=by positivity
        rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hH,neg_re];have heq:(n:ℝ)^(-s.re)=(n:ℝ)^(1-s.re)*((1:ℝ)/(n:ℝ)):=by rw[Real.rpow_sub hH,Real.rpow_one,Real.rpow_neg hH.le];field_simp[hH.ne']
        rw[heq];exact mR (hW n hn1 hnN) (by positivity)
    _=3 * ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by rw[← Finset.mul_sum]
    _≤3*(Real.log (N:ℝ)+1):=by gcongr;exact zZ N hK
    _≤3*(Real.log (|s.im| + 3)+1):=by linarith
    _≤5*Real.log (|s.im| + 3):=by linarith
 have hT2 : ‖(N:ℂ)^(1-s)/(s-1)‖≤ Real.log (|s.im| + 3):=by
  rw[norm_div,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho];have h0a:(1-s).re=1-s.re:=by simp
  rw[h0a];have h0b:|s.im|≤ ‖s-1‖:=by
   have:=Complex.abs_im_le_norm (s-1)
   simpa using this
  calc (N:ℝ)^(1-s.re) / ‖s-1‖
      ≤ 3/|s.im|:=div_le_div₀ (by positivity) (hW N hK le_rfl) (by linarith) h0b
    _≤1:=by rw[div_le_one (by linarith)];linarith
    _≤ Real.log (|s.im| + 3):=by linarith
 have hT3 : ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖≤24*Real.log (|s.im| + 3):=by
  have h06:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-s.re-1)):=
   qw N hG
  have hO:Summable (fun k:ℕ=>‖qh (N+k) s‖):=
   h06.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>qL (N+k) (by omega) s hG hs1)
  have hX : ‖∑' k:ℕ,qh (N+k) s‖ ≤ ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=by
   calc ‖∑' k:ℕ,qh (N+k) s‖
       ≤ ∑' k:ℕ,‖qh (N+k) s‖:=norm_tsum_le_tsum_norm hO
     _≤∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=
         Summable.tsum_le_tsum (fun k=>qL (N+k) (by omega) s hG hs1)
           hO h06
  have h07:∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)≤12/(N:ℝ):=by
   have h1:=jg N hK hG;have h00:1+1/s.re≤4:=by
    have:1/s.re≤3:=by rw[div_le_iff₀ hG];linarith
    linarith
   have hNp:(N:ℝ)^(-s.re)≤3/(N:ℝ):=by
    have heq:(N:ℝ)^(-s.re)=(N:ℝ)^(1-s.re)/(N:ℝ):=(by rw[Real.rpow_sub ho,Real.rpow_one,Real.rpow_neg ho.le];field_simp[ho.ne']);rw[heq];exact dR (hW N hK le_rfl) ho.le
   calc ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)
       ≤ (1+1/s.re)*(N:ℝ)^(-s.re):=h1
     _≤4*(3/(N:ℝ)):=
         mul_le_mul h00 hNp (Real.rpow_nonneg ho.le _) (by norm_num)
     _=12/(N:ℝ):=by ring
  have h02 : ‖s‖≤3*(N:ℝ):=by
   have h1 : ‖s‖≤|s.re| + |s.im|:=Complex.norm_le_abs_re_add_abs_im s
   have h2:|s.re|≤2:=by rw[abs_of_pos hG];exact hre_hi
   have h3:(3:ℝ)≤(N:ℝ):=by exact_mod_cast h03
   linarith
  calc ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖
      ≤ (3*(N:ℝ))*(12/(N:ℝ)):=
        mul_le_mul h02 (hX.trans h07) (norm_nonneg _) (by positivity)
    _=36:=by field_simp[ho.ne'];ring
    _≤24*Real.log (|s.im| + 3):=by linarith
 linarith

lemma z7 {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/(2*Real.log (|s.im| + 4))≤ s.re) (hre_hi:s.re≤3/2) :
  ‖deriv riemannZeta s‖≤120*(Real.log (|s.im| + 4))^2:=by
 have h04:2< Real.log (|s.im| + 4):=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hK:0< Real.log (|s.im| + 4):=by linarith
 let R:ℝ:=1/(2*Real.log (|s.im| + 4))
 have hO:0< R:=by positivity
 have h0a:R≤1/4:=(by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith);have ho:∀ z∈Metric.closedBall s R,3≤|z.im|∧1-1/Real.log (|z.im| + 3)≤ z.re∧z.re≤2∧z≠1:=by
  intro z hz;rw[Metric.mem_closedBall,dist_eq_norm] at hz;have hG:|z.re-s.re|≤ R:=by
   have:=Complex.abs_re_le_norm (z-s)
   simpa using this.trans hz
  have h05:|z.im-s.im|≤ R:=by
   have:=Complex.abs_im_le_norm (z-s)
   simpa using this.trans hz
  have hZ:|s.im| - R≤|z.im|:=by
   have:=abs_sub_abs_le_abs_sub s.im z.im
   rw[abs_sub_comm] at this;linarith
  have h00:|z.im|≤|s.im| + R:=by
   have:=abs_sub_abs_le_abs_sub z.im s.im
   linarith
  have hV:3≤|z.im|:=by linarith
  have h02:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  have hH:0< Real.log (|z.im| + 3):=
   lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
    (qK.trans (lL (by norm_num) (by linarith)))
  have hW:1-1/Real.log (|z.im| + 3)≤ z.re:=by
   have h1:s.re-R≤ z.re:=by linarith[(abs_le.mp hG).1]
   have h2:1/Real.log (|s.im| + 4)≤1/Real.log (|z.im| + 3):=
    one_div_le_one_div_of_le hH h02
   have h3:1/(2*Real.log (|s.im| + 4))+R=1/Real.log (|s.im| + 4):=(by simp only[R];ring)
   linarith
  have hX:z.re≤2:=by
   have h1:z.re≤ s.re+R:=by linarith[(abs_le.mp hG).2]
   linarith
  have h03:z≠1:=(by intro h;rw[h,one_im,abs_zero] at hV;linarith);exact ⟨hV,hW,hX,h03⟩
 have h06:DiffContOnCl ℂ riemannZeta (Metric.ball s R):=by
  have hcl:DifferentiableOn ℂ riemannZeta (Metric.closedBall s R):=(by intro z hz;exact (differentiableAt_riemannZeta (ho z hz).2.2.2).differentiableWithinAt);refine ⟨hcl.mono Metric.ball_subset_closedBall,?_⟩;rw[closure_ball s hO.ne'];exact hcl.continuousOn
 have hC:∀ z∈Metric.sphere s R,‖riemannZeta z‖≤60*Real.log (|s.im| + 4):=by
  intro z hz;have h08:z∈Metric.closedBall s R:=Metric.sphere_subset_closedBall hz;obtain ⟨him3,hre1,hre2,_⟩:=ho z h08;have h09:|z.im|≤|s.im| + R:=by rw[Metric.mem_sphere,dist_eq_norm] at hz;have h1:=(Complex.abs_im_le_norm (z-s)).trans hz.le;simp only[sub_im] at h1;linarith[abs_sub_abs_le_abs_sub z.im s.im]
  have h07:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  calc ‖riemannZeta z‖
      ≤ 60*Real.log (|z.im| + 3):=jm him3 hre1 hre2
    _≤60*Real.log (|s.im| + 4):=by linarith
 have hY:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hO h06 hC
 calc ‖deriv riemannZeta s‖
     ≤ 60*Real.log (|s.im| + 4)/R:=hY
   _=120*(Real.log (|s.im| + 4))^2:=by simp only[R];field_simp[hK.ne'];ring

lemma jh {x:ℝ} (hx:0< x) (t:ℝ) :
  1≤ ‖riemannZeta (1+(x:ℂ))‖ ^ 3 *‖riemannZeta (1+(x:ℂ)+I*(t:ℂ))‖ ^ 4 *‖riemannZeta (1+(x:ℂ)+2*I*(t:ℂ))‖:=by
 have h:=DirichletCharacter.norm_LFunction_product_ge_one (N:=1)
  (χ:=(1:DirichletCharacter ℂ 1)) hx t
 have ho:∀ w:ℂ,DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) w=riemannZeta w:=
  fun w=>congr_fun (DirichletCharacter.LFunction_modOne_eq (χ:=1)) w
 have hG:∀ w:ℂ,DirichletCharacter.LFunctionTrivChar 1 w=riemannZeta w:=(by intro w;rw[DirichletCharacter.LFunctionTrivChar,ho]);have hH:((1:DirichletCharacter ℂ 1)^2)=1:=one_pow 2;rw[hG,ho,hH,ho] at h;simpa only [norm_mul,norm_pow,ge_iff_le] using h

lemma jd {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)≤ s.re)
  (hre_hi:s.re≤1+1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)) :
  riemannZeta s≠0 ∧‖- deriv riemannZeta s/riemannZeta s‖ ≤ 4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9:=by
 let L:ℝ:=Real.log (|s.im| + 4)
 have h0i:2< L:=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hH:0< L:=by linarith
 let K:ℝ:=(10:ℝ)^5;have h02:K^4=(10:ℝ)^20:=by simp only[K];norm_num
 let x:ℝ:=1/(K^4*L^9);have hV:0< x:=by positivity
 have h06:x≤1:=by
  rw[div_le_one (by positivity)];have hL9:(1:ℝ)≤ L^9:=one_le_pow₀ (by linarith);have hK4:(1:ℝ)≤ K^4:=by simp only[K];norm_num
  nlinarith
 have ho:x≤1/(2*L):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have hL8:(1:ℝ)≤ L^8:=one_le_pow₀ (by linarith);have hK4:(2:ℝ)≤ K^4:=by simp only[K];norm_num
  have h1:2*L≤ K^4*L*L^8:=by nlinarith
  linarith[show K^4*L*L^8=K^4*L^9 by ring]
 have hO:x=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=(by simp only[x,L,h02])
 let s1:ℂ:=1+(x:ℂ)+I*(s.im:ℂ);let s2:ℂ:=1+(x:ℂ)+2*I*(s.im:ℂ);have h0a:=jh hV s.im;have hζ0 : ‖riemannZeta (1+(x:ℂ))‖≤6/x:=jR hV h06;have hζ2 : ‖riemannZeta s2‖≤120*L:=by
  have hK:|s2.im| = 2*|s.im|:=by simp[s2,abs_mul]
  have hW:s2.re=1+x:=by simp[s2]
  have h0m:Real.log (2*|s.im| + 3)≤2*L:=by
   have hsq:2*|s.im| + 3≤(|s.im| + 4)^2:=by nlinarith
   calc Real.log (2*|s.im| + 3)
       ≤ Real.log ((|s.im| + 4)^2):=lL (by linarith) hsq
     _=2*Real.log (|s.im| + 4):=by rw[Real.log_pow];ring
  have hb:=jm (s:=s2)
   (by rw[hK];linarith)
   (by
    rw[hW];have h0o:0< Real.log (|s2.im| + 3):=by
     rw[hK];exact lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
      (qK.trans (lL (by norm_num) (by linarith)))
    have:0≤1/Real.log (|s2.im| + 3):=by positivity
    linarith)
   (by rw[hW];linarith)
  rw[hK] at hb;linarith
 let m:ℝ:=1/(30*K^3*L^7);have h07:0< m:=by positivity
 have hζ1_ge:2*m≤ ‖riemannZeta s1‖:=by
  have h0b:(2*m)^4≤ ‖riemannZeta s1‖ ^ 4:=by
   have hX : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖ ≤ (6/x)^3*(120*L):=by gcongr
   have h09:0<(6/x)^3*(120*L):=by positivity
   have h0j:1≤(6/x)^3*(120*L) * ‖riemannZeta s1‖ ^ 4:=by
    have h1 : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s1‖ ^ 4 * ‖riemannZeta s2‖ =(‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖) * ‖riemannZeta s1‖ ^ 4:=by ring
    rw[h1] at h0a;exact h0a.trans (mR hX (by positivity))
   have h0c:(2*m)^4*((6/x)^3*(120*L))≤1:=by
    simp only[m,x];have hK0:K≠0:=by simp only[K];norm_num
    field_simp[hK0,hH.ne'];norm_num
   have h2:(2*m)^4*((6/x)^3*(120*L)) ≤ ((6/x)^3*(120*L)) * ‖riemannZeta s1‖ ^ 4:=h0c.trans h0j;nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (norm_nonneg _) h0b
 have h0p : ‖riemannZeta s1-riemannZeta s‖≤ m:=by
  let g:ℝ→ ℂ:=fun u=>riemannZeta ((u:ℂ)+I*(s.im:ℂ));have h0d:s=(s.re:ℂ)+I*(s.im:ℂ):=(by apply Complex.ext <;> simp);have h08:s1=((1+x:ℝ):ℂ)+I*(s.im:ℂ):=(by simp[s1]);have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have h04:∀ u∈Set.Icc s.re (1+x),HasDerivAt g (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) u:=by
   intro u _;have h0k:(u:ℂ)+I*(s.im:ℂ)≠1:=by
    intro h;have h0l:s.im=0:=by have:=congr_arg Complex.im h;simpa using this
    rw[h0l,abs_zero] at ht;linarith
   have h1:HasDerivAt riemannZeta (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ)))
     ((u:ℂ)+I*(s.im:ℂ)):=
    (differentiableAt_riemannZeta h0k).hasDerivAt
   have h0e:HasDerivAt (fun w:ℂ=>riemannZeta (w+I*(s.im:ℂ)))
     (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) (u:ℂ):=
    h1.comp_add_const (u:ℂ) (I*(s.im:ℂ))
   exact h0e.comp_ofReal
  have hY:∀ u∈Set.Icc s.re (1+x),‖deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))‖≤120*L^2:=by
   intro u hu;have hZ:((u:ℂ)+I*(s.im:ℂ)).im=s.im:=by simp
   have h05:((u:ℂ)+I*(s.im:ℂ)).re=u:=by simp
   have hb:=z7 (s:=(u:ℂ)+I*(s.im:ℂ))
    (by rw[hZ];exact ht)
    (by rw[hZ,h05];linarith[hu.1,ho])
    (by
     rw[h05]
     have:x≤1/2:=ho.trans (by
      rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
     linarith[hu.2])
   rwa[hZ] at hb
  have h0f : ‖g (1+x)-g s.re‖≤(120*L^2) * ‖(1+x)-s.re‖:=by
   refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu=>(h04 u hu).hasDerivWithinAt)
    hY (convex_Icc s.re (1+x))
    ⟨le_rfl,hG⟩ ⟨hG,le_rfl⟩
  have h0g:g (1+x)-g s.re=riemannZeta s1-riemannZeta s:=(by simp only[g,← h08,← h0d]);rw[h0g] at h0f;have h0n : ‖(1+x)-s.re‖≤2*x:=by rw[Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have h0h:(120*L^2)*(2*x)≤ m:=(by simp only[x,m,K];field_simp[hH.ne'];norm_num)
  calc ‖riemannZeta s1-riemannZeta s‖
      ≤ (120*L^2) * ‖(1+x)-s.re‖:=h0f
    _≤(120*L^2)*(2*x):=by gcongr
    _≤ m:=h0h
 have hζs_ge:m≤ ‖riemannZeta s‖:=(by have h1:=norm_sub_norm_le (riemannZeta s1) (riemannZeta s);linarith);have hζs_ne:riemannZeta s≠0:=(by intro h;rw[h,norm_zero] at hζs_ge;linarith);refine ⟨hζs_ne,?_⟩;have h00 : ‖deriv riemannZeta s‖≤120*L^2:=by
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  refine z7 ht ?_ ?_
  · change 1-1/(2*L)≤ s.re;linarith
  ·
   have:x≤1/2:=ho.trans (by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   linarith
 rw[norm_div,norm_neg]
 calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
     ≤ (120*L^2)/m:=div_le_div₀ (by positivity) h00 h07 hζs_ge
   _=3600*K^3*L^9:=by simp only[m];field_simp[hH.ne'];ring
   _≤4*(10:ℝ)^18*L^9:=by
       simp only[K];have hL9:0≤ L^9:=by positivity
       nlinarith

lemma qA {s:ℂ} (hs:1≤ s.re):riemannZeta₁ s≠0:=by
 by_cases hs1:s=1
 · rw[hs1,riemannZeta₁_one];exact one_ne_zero
 ·
  have hne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs
  intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hne;exact hne rfl

lemma zn :
  ∃ (δ₀ C_loc:ℝ),0< δ₀∧δ₀≤1/2∧0< C_loc ∧∀ s:ℂ,1 - δ₀≤ s.re→ s.re≤2→|s.im|≤4 → riemannZeta₁ s≠0∧‖q4 s‖≤ C_loc:=by
 let K:Set ℂ:=Set.Icc (1:ℝ) 2 ×ℂ Set.Icc (-4:ℝ) 4;have ho:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc;let U:Set ℂ:={s:ℂ | riemannZeta₁ s≠0}
 have hH:IsOpen U:=
  isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
 have hKU:K⊆U:=fun s hs=>qA hs.1.1;obtain ⟨r,hr_pos,hr_sub⟩:=ho.exists_thickening_subset_open hH hKU;let δ₀:ℝ:=min (r/2) (1/2);have hδ₀_pos:0< δ₀:=lt_min (half_pos hr_pos) (by norm_num);have hδ₀_le : δ₀≤1/2:=min_le_right _ _;let R:Set ℂ:=Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-4:ℝ) 4;have hG:IsCompact R:=isCompact_Icc.reProdIm isCompact_Icc;have hRU:R⊆U:=by
  intro s hs;apply hr_sub;rw[Metric.mem_thickening_iff];let w:ℂ:=((max 1 s.re:ℝ):ℂ)+I*(s.im:ℂ);have hK:w.re=max 1 s.re:=by simp[w]
  have hO:w.im=s.im:=by simp[w]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change w.re∈Set.Icc 1 2;rw[hK];exact ⟨le_max_left _ _,max_le (by norm_num) hs.1.2⟩
  · change w.im∈Set.Icc (-4) 4;rw[hO];exact hs.2
  ·
   rw[dist_eq_norm]
   have hsw:s-w=((s.re-max 1 s.re:ℝ):ℂ):=(by apply Complex.ext <;> simp[w]);rw[hsw,Complex.norm_real,Real.norm_eq_abs];have h1:|s.re-max 1 s.re|≤ δ₀:=by
    rcases le_total 1 s.re with h | h
    · rw[max_eq_right h,sub_self,abs_zero];exact hδ₀_pos.le
    · rw[max_eq_left h,abs_of_nonpos (by linarith)];linarith[hs.1.1]
   exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
 have hV:ContinuousOn (fun s:ℂ=>‖q4 s‖) R:=by
  refine ContinuousOn.norm ?_
  intro s hs;exact (qi (hRU hs)).continuousAt.continuousWithinAt
 have hW:BddAbove ((fun s:ℂ=>‖q4 s‖) '' R):=
  (hG.image_of_continuousOn hV).bddAbove
 obtain ⟨M,hM⟩:=hW;refine ⟨δ₀,max M 1,hδ₀_pos,hδ₀_le,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩;intro s hre1 hre2 him;have hsR:s∈R:=⟨⟨hre1,hre2⟩,abs_le.mp him⟩;refine ⟨hRU hsR,?_⟩;exact (hM ⟨s,hsR,rfl⟩).trans (le_max_left _ _)

lemma qp {s:ℂ} (hs:1< s.re) :
  ‖LSeries (fun n=>(vM n:ℂ)) s‖ ≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=by
 have ho:∀ n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖ =(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by
  intro n
  by_cases hn:n=0
  · simp[LSeries.term,hn]
  ·
   simp only[LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs]
   have hK:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;rw[abs_of_nonneg hΛ,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hK];rw[← Complex.ofReal_cpow hK.le,← Complex.ofReal_div,Complex.ofReal_re]
 have hH:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) s n‖):=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
 have hG:Summable (fun n:ℕ =>LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n):=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)
 calc ‖LSeries (fun n=>(vM n:ℂ)) s‖
     ≤ ∑' n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖:=
       norm_tsum_le_tsum_norm hH
   _ = ∑' n:ℕ,(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by congr 1;ext n;exact ho n
   _=(LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)).re:=by rw[LSeries,Complex.re_tsum hG]
   _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=
       Complex.re_le_norm _

theorem zm :
  ∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9:=by
 obtain ⟨δ₀,C_loc,hδ₀_pos,hδ₀_le,hCloc_pos,hloc⟩:=zn;have hH:0< Real.log 4:=Real.log_pos (by norm_num);have hK:1≤ Real.log 4:=by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]
 let c_zf:ℝ:=min (1/(512*(10:ℝ)^20)) (min (1/4) (δ₀*(Real.log 4)^9));have hZ:0< c_zf:=lt_min (by positivity) (lt_min (by norm_num) (by positivity));have h06:c_zf≤1/4:=(min_le_right _ _).trans (min_le_left _ _);let C_ld:ℝ:=max C_loc (512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2);have hV:0< C_ld:=lt_of_lt_of_le hCloc_pos (le_max_left _ _);refine ⟨c_zf,C_ld,hZ,h06,hV,?_⟩;intro T hT s hre_lo hre_hi him_le;have hO:1≤ Real.log T:=hK.trans (lL (by norm_num) hT);have h04:0< Real.log T:=by linarith
 have ho:1≤(Real.log T)^9:=one_le_pow₀ hO
 by_cases him4:|s.im|≤4
 ·
  have hW:1 - δ₀≤ s.re:=by
   have h1:c_zf/(Real.log T)^9≤ δ₀:=by
    have hcz:c_zf≤ δ₀*(Real.log 4)^9:=(min_le_right _ _).trans (min_le_right _ _);have h07:(Real.log 4)^9≤(Real.log T)^9:=
     pL hH.le (lL (by norm_num) hT) 9
    rw[div_le_iff₀ (by positivity)]
    calc c_zf≤ δ₀*(Real.log 4)^9:=hcz
      _≤ δ₀*(Real.log T)^9:=by gcongr
   linarith
  obtain ⟨hne,hb⟩:=hloc s hW hre_hi him4;refine ⟨hne,?_⟩
  calc ‖q4 s‖
      ≤ C_loc:=hb
    _≤ C_ld:=le_max_left _ _
    _≤ C_ld*(Real.log T)^9:=le_mul_of_one_le_right hV.le ho
 ·
  push Not at him4
  have h08:Real.log (|s.im| + 4)≤2*Real.log T:=by
   have hsq:|s.im| + 4≤ T^2:=by nlinarith
   calc Real.log (|s.im| + 4)
       ≤ Real.log (T^2):=lL (by linarith) hsq
     _=2*Real.log T:=by rw[Real.log_pow];ring
  have h00:0< Real.log (|s.im| + 4):=by
   exact lt_of_lt_of_le (by norm_num:(0:ℝ)<2)
    (zB.le.trans (lL (by norm_num) (by linarith)))
  have h02:(Real.log (|s.im| + 4))^9≤512*(Real.log T)^9:=by
   calc (Real.log (|s.im| + 4))^9
       ≤ (2*Real.log T)^9:=pL h00.le h08 9
     _=512*(Real.log T)^9:=by ring
  let x:ℝ:=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)
  have h03:0< x:=by positivity
  have hG:s≠1:=(by intro h;rw[h,one_im,abs_zero] at him4;linarith);have h05 : ‖(s-1)⁻¹‖≤1:=by
   rw[norm_inv];have h1:4≤ ‖s-1‖:=by
    have:=Complex.abs_im_le_norm (s-1)
    simp only[sub_im,one_im,sub_zero] at this;linarith
   exact inv_le_one_of_one_le₀ (by linarith)
  by_cases hsre_le:s.re≤1+x
  ·
   have hX:1-x≤ s.re:=by
    have h1:c_zf/(Real.log T)^9≤ x:=by
     have hcz:c_zf≤1/(512*(10:ℝ)^20):=min_le_left _ _
     calc c_zf/(Real.log T)^9
         ≤ (1/(512*(10:ℝ)^20))/(Real.log T)^9:=by gcongr
       _=1/((10:ℝ)^20*(512*(Real.log T)^9)):=by ring
       _≤1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=by gcongr
    linarith
   obtain ⟨hζne,hld⟩:=jd him4.le hX hsre_le;have hζ1ne:riemannZeta₁ s≠0:=by intro h;rw[riemannZeta_eq_inv_sub_mul hG,h,mul_zero] at hζne;exact hζne rfl
   refine ⟨hζ1ne,?_⟩;rw[qz hG hζ1ne]
   calc ‖-deriv riemannZeta s/riemannZeta s-(s-1)⁻¹‖
       ≤ ‖-deriv riemannZeta s/riemannZeta s‖ + ‖(s-1)⁻¹‖:=norm_sub_le _ _
     _≤4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9+1:=by gcongr
     _≤4*(10:ℝ)^18*(512*(Real.log T)^9)+1:=by gcongr
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
  ·
   push Not at hsre_le
   have hY:1< s.re:=by linarith
   have hζ1ne:riemannZeta₁ s≠0:=qA hY.le;refine ⟨hζ1ne,?_⟩;rw[qb hY];have h0c:=qp hY;have h09:LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ) =q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(s.re:ℂ)) (by simpa using hY)
    linear_combination -h
   have h0a : ‖q4 (s.re:ℂ)‖≤ C_loc:=
    (hloc (s.re:ℂ) (by simp;linarith) (by simp[hre_hi]) (by simp)).2
   have h0b : ‖((s.re:ℂ)-1)⁻¹‖≤1/x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),one_div];exact inv_anti₀ h03 (by linarith));have h0d:1/x≤512*(10:ℝ)^20*(Real.log T)^9:=(by simp only[x,one_div,inv_inv];nlinarith[h02])
   calc ‖LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) s‖ + ‖(s-1)⁻¹‖:=
         norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖ + 1:=by gcongr
     _ = ‖q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹‖ + 1:=by rw[h09]
     _≤(‖q4 (s.re:ℂ)‖ + ‖((s.re:ℂ)-1)⁻¹‖)+1:=by gcongr;exact norm_add_le _ _
     _≤ C_loc+512*(10:ℝ)^20*(Real.log T)^9+1:=by linarith
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _

lemma qc {a:ℝ} (ha:0< a) (w:ℝ) :
  ∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =((a:ℂ)+(2 * π*w:ℝ)*I)⁻¹:=by
 let z:ℂ:=-((a:ℂ)+(2 * π*w:ℝ)*I);have ho:z.re<0:=by simp[z,ha]
 have heq:∀ u:ℝ,Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =Complex.exp (z*(u:ℂ)):=(by intro u;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[z];push_cast;ring);simp_rw[heq];rw[integral_exp_mul_complex_Ioi ho 0];simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero,z,neg_div_neg_eq,one_div]

lemma qC {c:ℝ} (hc:0< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have ho:∀ t:ℝ,‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖ ≤ (c*(c^2+t^2))⁻¹:=by
  intro t;rw[norm_inv,norm_mul,norm_mul];have h0:c≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I)
   simpa[abs_of_pos hc] using this
  have h1:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+1+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,one_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,one_im,mul_im,mul_one,zero_add];nlinarith);have h2:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+2+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,re_ofNat,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,im_ofNat,mul_im,mul_one,zero_add];nlinarith);have hsq:c*(c^2+t^2) ≤ ‖(c:ℂ)+(t:ℂ)*I‖ * ‖(c:ℂ)+1+(t:ℂ)*I‖ *‖(c:ℂ)+2+(t:ℂ)*I‖:=by
   have hH:c^2+t^2 ≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=by
    calc c^2+t^2
        = Real.sqrt (c^2+t^2)*Real.sqrt (c^2+t^2):=
          (Real.mul_self_sqrt (by positivity)).symm
      _≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
   calc c*(c^2+t^2)
       ≤ ‖(c:ℂ)+(t:ℂ)*I‖ *(‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖):=
         mul_le_mul h0 hH (by positivity) (norm_nonneg _)
     _=_:=by ring
  exact inv_anti₀ (by positivity) hsq
 have hK:Integrable (fun t:ℝ=>(c*(c^2+t^2))⁻¹):=by
  have h1:Integrable (fun t:ℝ=>(1+(t/c)^2)⁻¹):=by
   simpa[div_eq_mul_inv,mul_comm] using
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2:Integrable (fun t:ℝ=>(c^3)⁻¹ * (1+(t/c)^2)⁻¹):=h1.const_mul _;refine h2.congr (Eventually.of_forall fun t=>?_);field_simp[hc.ne']
 refine hK.mono' ?_ (Eventually.of_forall ho);have hG:Continuous (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
  refine Continuous.inv₀ (by fun_prop) fun t=>?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
  · intro h;have:=congr_arg Complex.re h;simp at this;linarith
 exact hG.aestronglyMeasurable

lemma jO {c:ℝ} (hc:1< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have hc0:0< c:=by linarith
 have h3:=(qC hc0).norm.const_mul (c-1)⁻¹;refine h3.mono' ?_ (Eventually.of_forall fun t=>?_)
 ·
  have ho:Continuous (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
   refine Continuous.inv₀ (by fun_prop) fun t=>?_
   refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
   · intro h;have:=congr_arg Complex.re h;simp at this;linarith
  exact ho.aestronglyMeasurable
 ·
  have hG:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)-1+(t:ℂ)*I) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[hG,mul_inv,norm_mul,norm_inv];have hH:c-1≤ ‖(c:ℂ)-1+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)-1+(t:ℂ)*I)
   simpa[abs_of_pos (show 0< c-1 by linarith)] using this
  gcongr

noncomputable def qk (c u:ℝ):ℂ:=
 if 0≤ u then (((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ) else 0

lemma zU (c:ℝ):Continuous (qk c):=by
 unfold qk;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp

lemma zY {c:ℝ} (hc:0< c):Integrable (qk c):=by
 have hG:IntegrableOn (qk c) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/2:ℝ):ℂ)*((Real.exp (-c*u):ℂ) -
     2*(Real.exp (-(c+1)*u):ℂ)+(Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=((h1.sub (h2.const_mul (2:ℂ))).add h3).const_mul ((1/2:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=by rw[← Real.exp_add];congr 1;ring
  have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have hK:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=(by rw[← he1,← he2];ring);exact_mod_cast hK.symm
 have hO:IntegrableOn (qk c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[qk]
  · simp[qk,not_le.mpr hlt]
 have ho:IntegrableOn (qk c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho

lemma ju {c:ℝ} (hc:0< c) (w:ℝ) :
  𝓕 (qk c) w =(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • qk c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*qk c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*qk c u):=by
   refine (zY hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zU c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*qk c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[qk]
   · simp[qk,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hO:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*qk c u)
   (fun u:ℝ=>((1/2:ℝ):ℂ)*((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
     2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) +Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have hH:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=by
   have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=(by rw[← Real.exp_add];congr 1;ring);have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← he1,← he2];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hO,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi1:=hi c hc;have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>2*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 2;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
   2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hi1.sub hK
 rw[integral_add hV hi3,integral_sub hi1 hK,integral_const_mul,qc hc w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have h1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have h2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have h3:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have h4:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[h1,h2,h3,h4];push_cast;field_simp[hs0,hs1,hs2];ring

lemma jU {c:ℝ} (hc:0< c) {x:ℝ} (hx:0< x) {n:ℕ} (hn:1≤ n) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =if (n:ℝ)≤ x then (((1/2:ℝ)*(x-(n:ℝ))^2:ℝ):ℂ) else 0:=by
 have hG:Integrable (𝓕 (qk c)):=by
  have h05 : 𝓕 (qk c)=fun w:ℝ =>(((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact ju hc w);rw[h05];exact (qC hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h06:=(zU c).fourierInv_fourier_eq (zY hc) hG;have ho:(0:ℝ)<(n:ℝ):=by positivity
 let u:ℝ:=Real.log (x/(n:ℝ));have hK:=congr_fun h06 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[ju hc] at hK;have h07:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = qk c u:=(by rw[← hK,h07,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2)*(n:ℝ)^(-c):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;rw[div_eq_mul_inv,← mul_assoc];congr 1;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx.ne';have hZ:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[Complex.cpow_def_of_ne_zero hY,Complex.cpow_def_of_ne_zero hZ,← Complex.exp_add];have h00:Complex.log (x:ℂ)=(Real.log x:ℂ):=(Complex.ofReal_log hx.le).symm;have h02:Complex.log (n:ℂ)=(Real.log (n:ℝ):ℂ):=by rw[← Complex.ofReal_natCast,Complex.ofReal_log ho.le]
  rw[h00,h02];have hA:A=Complex.exp ((Real.log x:ℂ)*((c:ℂ)+2)+(Real.log (n:ℝ):ℂ)*(-(c:ℂ))):=by simp only[A,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];rw[Complex.ofReal_exp];congr 1;push_cast;ring
  rw[hA,← Complex.exp_add];congr 1;have h03:u=Real.log x-Real.log (n:ℝ):=Real.log_div hx.ne' ho.ne';rw[h03];push_cast;ring
 simp_rw[hO] at hH;rw[hH]
 by_cases hnx:(n:ℝ)≤ x
 ·
  have h04:0≤ u:=Real.log_nonneg ((one_le_div ho).mpr hnx)
  simp only[qk,h04,hnx,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-c*u)=x^(-c)*(n:ℝ)^c:=by rw[show u=Real.log x-Real.log (n:ℝ) from Real.log_div hx.ne' ho.ne',Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];congr 1;ring
  have h2:Real.exp (-u)=(n:ℝ)/x:=(by rw[show u=Real.log (x/(n:ℝ)) from rfl,Real.exp_neg,Real.exp_log (div_pos hx ho),inv_div]);rw[h1,h2];have h3:x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)=x^2:=by
   have hx1:x^(c+2)*x^(-c)=x^(2:ℝ):=(by rw[← Real.rpow_add hx];congr 1;ring);have hn1:(n:ℝ)^(-c)*(n:ℝ)^c=1:=(by rw[← Real.rpow_add ho,neg_add_cancel,Real.rpow_zero])
   calc x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)
       = (x^(c+2)*x^(-c))*((n:ℝ)^(-c)*(n:ℝ)^c):=by ring
     _=x^(2:ℝ)*1:=by rw[hx1,hn1]
     _=x^2:=by rw[mul_one,Real.rpow_two]
  have h4:x^2*(1-(n:ℝ)/x)^2=(x-(n:ℝ))^2:=(by field_simp[hx.ne'])
  calc x^(c+2)*(n:ℝ)^(-c)*((1/2:ℝ)*(x^(-c)*(n:ℝ)^c)*(1-(n:ℝ)/x)^2)
      = (1/2:ℝ)*(x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c))*(1-(n:ℝ)/x)^2:=by ring
    _=(1/2:ℝ)*(x^2*(1-(n:ℝ)/x)^2):=by rw[h3];ring
    _=(1/2:ℝ)*(x-(n:ℝ))^2:=by rw[h4]
 ·
  have hW : ¬ 0≤ u:=by
   push Not at hnx ⊢;exact Real.log_neg (div_pos hx ho) ((div_lt_one ho).mpr hnx)
  simp[qk,hW,hnx]

noncomputable def ql (c u:ℝ):ℂ:=
 if 0≤ u then (((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ) else 0

lemma zT (c:ℝ):Continuous (ql c):=by
 unfold ql;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp

lemma zW {c:ℝ} (hc:1< c):Integrable (ql c):=by
 have hG:IntegrableOn (ql c) (Set.Ioi 0):=by
  have h0:IntegrableOn (fun u:ℝ=>(Real.exp (-(c-1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c-1)) (by linarith) 0)
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Real.exp (-(c-1)*u):ℂ) -
     3*(Real.exp (-c*u):ℂ)+3*(Real.exp (-(c+1)*u):ℂ)) -
     (Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=
   (((h0.sub (h1.const_mul (3:ℂ))).add (h2.const_mul (3:ℂ))).sub h3).const_mul ((1/6:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hK:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  exact_mod_cast hK.symm
 have hO:IntegrableOn (ql c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[ql]
  · simp[ql,not_le.mpr hlt]
 have ho:IntegrableOn (ql c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho

lemma jt {c:ℝ} (hc:1< c) (w:ℝ) :
  𝓕 (ql c) w =(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • ql c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*ql c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*ql c u):=by
   refine (zW hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zT c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*ql c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[ql]
   · simp[ql,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hX:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*ql c u)
   (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
     3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) -
    Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hH:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hX,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi0:=hi (c-1) (by linarith);have hi1:=hi c (by linarith);have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-c*u):ℂ))) (Set.Ioi 0):=hi1.const_mul 3;have hO:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 3;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
   3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ)))
   (Set.Ioi 0):=hi0.sub hK
 have hW:IntegrableOn (fun u:ℝ =>(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
    3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hV.add hO
 rw[integral_sub hW hi3,integral_add hV hO,integral_sub hi0 hK,integral_const_mul,integral_const_mul,qc (by linarith:0< c-1) w,qc (by linarith:0< c) w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hY:s-1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have e0:((c-1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s-1:=(by simp only[s];push_cast;ring);have e1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have e2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have f0:(c:ℂ)-1+(2 * π*w:ℝ)*I=s-1:=by simp only[s];ring
 have f1:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have f2:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[e0,e1,e2,f0,f1,f2];push_cast;field_simp[hY,hs0,hs1,hs2];ring

lemma jX {c:ℝ} (hc:1< c) {x:ℝ} (hx:1≤ x) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =(((1/6:ℝ)*(x-1)^3:ℝ):ℂ):=by
 have hG:Integrable (𝓕 (ql c)):=by
  have hZ : 𝓕 (ql c)=fun w:ℝ =>(((c:ℂ)-1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact jt hc w);rw[hZ];exact (jO hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h00:=(zT c).fourierInv_fourier_eq (zW hc) hG;have ho:0< x:=by linarith
 let u:ℝ:=Real.log x;have hW:0≤ u:=Real.log_nonneg hx;have hK:=congr_fun h00 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[jt hc] at hK;have h02:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = ql c u:=(by rw[← hK,h02,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have h03:A*Complex.exp (↑(u*t)*I) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I):=by rw[Complex.cpow_def_of_ne_zero hY,← Complex.ofReal_log ho.le];simp only[A,Real.rpow_def_of_pos ho,Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[u];push_cast;ring
  have h04:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)+(t:ℂ)*I-1) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[h04,mul_inv,← mul_assoc,h03,div_eq_mul_inv];ring
 simp_rw[hO] at hH;rw[hH];simp only[ql,hW,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-(c-1)*u)=x^(1-c):=by rw[Real.rpow_def_of_pos ho];congr 1;simp only[u];ring
 have h2:Real.exp (-u)=x⁻¹:=(by rw[Real.exp_neg,Real.exp_log ho]);rw[h1,h2];have h3:x^(c+2)*x^(1-c)=x^3:=by
  rw[← Real.rpow_add ho,show (c+2)+(1-c)=(3:ℝ) by ring]
  norm_cast
 have h4:x^3*(1-x⁻¹)^3=(x-1)^3:=(by field_simp[ho.ne'])
 calc x^(c+2)*((1/6:ℝ)*x^(1-c)*(1-x⁻¹)^3)
     = (1/6:ℝ)*(x^(c+2)*x^(1-c))*(1-x⁻¹)^3:=by ring
   _=(1/6:ℝ)*(x^3*(1-x⁻¹)^3):=by rw[h3];ring
   _=(1/6:ℝ)*(x-1)^3:=by rw[h4]

noncomputable def z2 (x:ℝ):ℝ:=
 ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*(x-(n:ℝ))^2

noncomputable def q6 (x:ℝ) (s:ℂ):ℂ:=
 q4 s*(x:ℂ)^(s+2)/(s*(s+1)*(s+2))

lemma j5 {c x:ℝ} (hc:1< c) (hx:1≤ x) :
  (((z2 x-(1/6:ℝ)*(x-1)^3:ℝ):ℂ)) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I):=by
 have hG:0< x:=by linarith
 have hc0:0< c:=by linarith
 let K:ℂ→ ℂ:=fun s=>(x:ℂ)^(s+2)/(s*(s+1)*(s+2));let F:ℕ→ ℝ→ ℂ:=fun n t =>LSeries.term (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) n *K ((c:ℂ)+(t:ℂ)*I);have hX:∀ n:ℕ,AEStronglyMeasurable (F n) volume:=by
  intro n
  by_cases hn:n=0
  ·
   have h0:F n=fun _=>0:=by ext t;simp[F,LSeries.term,hn]
   rw[h0];exact aestronglyMeasurable_const
  ·
   have h00:Continuous (F n):=by
    simp only[F,LSeries.term,hn,↓reduceIte,K];have h1:Continuous (fun t:ℝ=>(n:ℂ)^((c:ℂ)+(t:ℂ)*I)):=by have h04:(n:ℂ)∈slitPlane:=Or.inl (by simp;exact nP hn);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>h04)
    have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=(by have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>hH));have h0d:∀ t:ℝ,(n:ℂ)^((c:ℂ)+(t:ℂ)*I)≠0:=(by intro t;rw[Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)];exact Complex.exp_ne_zero _);have h0e:∀ t:ℝ,((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)≠0:=by
     intro t;refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact (continuous_const.div h1 h0d).mul (h2.div (by fun_prop) h0e)
   exact h00.aestronglyMeasurable
 have hO:Integrable (fun t:ℝ=>‖K ((c:ℂ)+(t:ℂ)*I)‖):=by
  have h06:∀ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖ =x^(c+2) * ‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖:=by
   intro t;simp only[K,norm_div,norm_inv];rw[Complex.norm_cpow_eq_rpow_re_of_pos hG,div_eq_mul_inv];have hre:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
   have h0f:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
   rw[hre,h0f]
  simp_rw[h06];exact (qC hc0).norm.const_mul _
 have ho:(∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ)≠⊤:=by
  let M:ℝ:=∫ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖;have h0a:0≤ M:=integral_nonneg fun _=>norm_nonneg _;have h02:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ =ENNReal.ofReal (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=by
   intro n;have h07:∀ t:ℝ,‖F n t‖ =‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
    intro t;simp only[F,norm_mul];congr 1
    by_cases hn:n=0
    · simp[LSeries.term,hn]
    ·
     simp only[LSeries.term,hn,↓reduceIte,norm_div]
     have h05:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h05,Complex.norm_cpow_eq_rpow_re_of_pos h05];simp
   simp_rw[← ofReal_norm,h07];rw[ENNReal.ofReal_mul (norm_nonneg _)];have h1:∀ t:ℝ,ENNReal.ofReal
     (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖) =ENNReal.ofReal ‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *ENNReal.ofReal ‖K ((c:ℂ)+(t:ℂ)*I)‖:=fun t =>ENNReal.ofReal_mul (norm_nonneg _)
   simp_rw[h1,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];congr 1;rw[← ofReal_integral_eq_lintegral_ofReal hO (Eventually.of_forall fun _=>norm_nonneg _)]
  simp_rw[h02];have h0b:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=
   (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(c:ℂ)) (by simpa using hc)).norm.mul_right M
  rw[← ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (norm_nonneg _) h0a) h0b];exact ENNReal.ofReal_ne_top
 have hY:=integral_tsum hX ho;have hV:∀ n:ℕ,(2 * π : ℂ)⁻¹ * ∫ t:ℝ,F n t =if 1≤ n∧(n:ℝ)≤ x then
    (((1/2:ℝ)*vM n*(x-(n:ℝ))^2:ℝ):ℂ)
   else 0:=by
  intro n
  by_cases hn:n=0
  · simp[F,LSeries.term,hn]
  ·
   have hn1:1≤ n:=nP hn
   have h08:∀ t:ℝ,F n t =(vM n:ℂ) *((x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) *(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))):=by
    intro t;simp only[F,LSeries.term,hn,↓reduceIte,K,Complex.cpow_neg];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
    have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
    rw[h1,h2];ring
   simp_rw[h08];rw[integral_const_mul,← mul_assoc,mul_comm (2 * π : ℂ)⁻¹ _,mul_assoc,jU hc0 hG hn1]
   by_cases hnx:(n:ℝ)≤ x
   ·
    simp only[hn1,hnx,and_self,↓reduceIte]
    push_cast;ring
   · simp[hnx]
 have h03:((z2 x:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by
  have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=(by ext t;simp only[F,LSeries,tsum_mul_right]);rw[← hK,hY,← tsum_mul_left];simp_rw[hV];rw[tsum_eq_sum (s:=Finset.Icc 1 (Nat.floor x))]
  ·
   simp only[z2,Complex.ofReal_sum]
   refine Finset.sum_congr rfl fun n hn=>?_
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;simp[hn1,hnx]
  ·
   intro n hn
   simp only[Finset.mem_Icc,not_and_or,not_le] at hn
   by_cases hn1:1≤ n
   ·
    have hgt:Nat.floor x< n:=hn.resolve_left (not_lt.mpr hn1)
    have h0c:x<(n:ℝ):=(Nat.floor_lt hG.le).mp hgt;simp[not_le.mpr h0c]
   · simp[hn1]
 have h4:=jX hc hx;have h09:Integrable (fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)‖ ≤ ‖LSeries (fun k=>(vM k:ℂ)) (c:ℂ)‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul];have hre:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   have hle:=qp (s:=(c:ℂ)+(t:ℂ)*I) (by rw[hre];exact hc);rw[hre] at hle;gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by ext t;simp only[F,LSeries,tsum_mul_right]
  rw[← hK];exact AEStronglyMeasurable.tsum hX
 have hZ:Integrable (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)‖ ≤ (c-1)⁻¹ * ‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul,norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
    have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
    simpa[abs_of_pos (show 0< c-1 by linarith)] using this
   gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have h00:Continuous (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
   have h1:Continuous (fun t:ℝ=>((c:ℂ)+(t:ℂ)*I-1)⁻¹):=by
    refine Continuous.inv₀ (by fun_prop) fun t=>?_
    intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h2:Continuous (fun t:ℝ=>K ((c:ℂ)+(t:ℂ)*I)):=by
    simp only[K];have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine (Continuous.cpow continuous_const (by fun_prop) (fun _=>hH)).div (by fun_prop) fun t=>?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    · intro h;have:=congr_arg Complex.re h;simp at this;linarith
   exact h1.mul h2
  exact h00.aestronglyMeasurable
 have h4':(((1/6:ℝ)*(x-1)^3:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I):=by
  rw[← h4];congr 1;congr 1;ext t;simp only[K];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
  have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
  rw[h1,h2];ring
 rw[Complex.ofReal_sub,h03,h4',← mul_sub,← integral_sub h09 hZ];congr 1;congr 1;ext t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[hc]
 rw[q6,qb hre];simp only[K];ring

lemma qU {u:ℝ} (hu:0< u) (m:ℕ) :
  Real.exp (-u)≤(m.factorial:ℝ)/u^m:=by
 have h1:u^m/(m.factorial:ℝ)≤ Real.exp u:=
  Real.pow_div_factorial_le_exp u hu.le m
 rw[Real.exp_neg,le_div_iff₀ (pow_pos hu m)];have h2:u^m≤(m.factorial:ℝ)*Real.exp u:=by
  have hf:(0:ℝ)<(m.factorial:ℝ):=by positivity
  rwa[div_le_iff₀ hf,mul_comm] at h1
 have h3:=mL h2 (inv_nonneg.mpr (eP u).le);rw[mul_left_comm,inv_mul_cancel₀ (eP u).ne',mul_one] at h3;simpa[mul_comm] using h3

private lemma qq (m:ℕ) :
  ∃ K:ℝ,0< K∧∀ {u:ℝ},0< u→ Real.exp (-u)≤ K/u^m:=
 ⟨(m.factorial:ℝ),Nat.cast_pos.mpr (Nat.factorial_pos m),fun hu=>qU hu m⟩

private lemma j1
  {c_zf C_ld:ℝ} (hc_pos:0< c_zf) (hc_le:c_zf≤1/4) (hC_pos:0< C_ld)
  (hzf:∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*(Real.log T)^9)
  {x:ℝ} (hxX0:Real.exp ((2:ℝ)^11)≤ x) :
  let u:ℝ:=(Real.log x)^((1:ℝ)/11)
  let T:ℝ:=Real.exp u
  let c:ℝ:=1+1/Real.log x
  ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 +2*(C_ld*u^9*Real.exp 1*x^3/T^3) +C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
  let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0i:2≤ X0:=by
   have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
   have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
   exact h2.trans (Real.exp_le_exp.mpr h1)
  have hx2:2≤ x:=h0i.trans hxX0;have hx1:1≤ x:=by linarith
  have hK:0< x:=by linarith
  have h09:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have hH:0< Real.log x:=by linarith
  intro u T c;have h0j:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) h09 (by positivity)
  have h0k:0< u:=by linarith
  have h0x:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul hH.le];norm_num);have h0l:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0j)
  have ho:0< T:=by linarith
  have h0h:Real.log T=u:=Real.log_exp u;have h0a:1< c:=by simp only[c];linarith[div_pos one_pos hH]
  have h0b:c≤2:=by
   simp only[c]
   have:1/Real.log x≤1:=by rw[div_le_one hH];linarith
   linarith
  let σ₁:ℝ:=1-c_zf/u^9;have hσ1_ge:3/4≤ σ₁:=by
   simp only[σ₁];have hu9:1≤ u^9:=one_le_pow₀ (by linarith);have h1g:c_zf/u^9≤1/4:=by
    calc c_zf/u^9≤ c_zf/1:=dL hc_pos.le one_pos hu9
      _=c_zf:=div_one _
      _≤1/4:=hc_le
   linarith
  have hσ1_lt_c : σ₁< c:=by
   have:0< c_zf/u^9:=by positivity
   linarith
  have hW:∀ s∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T,riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*u^9:=(by intro s hs;rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)] at hs;have h:=hzf T h0l s (by rw[h0h];exact hs.1.1) (hs.1.2.trans h0b) (abs_le.mpr hs.2);rwa[h0h] at h);have hX:DifferentiableOn ℂ (q6 x) (Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T):=by
   intro s hs;have h0e:0< s.re:=by rw[Set.uIcc_of_le hσ1_lt_c.le] at hs;linarith[hs.1.1]
   have h0y:s≠0:=by intro h;rw[h,zero_re] at h0e;linarith
   have h0z:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h14:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have hd1:DifferentiableAt ℂ q4 s:=
    qi (hW s hs).1
   have hd2:DifferentiableAt ℂ (fun z:ℂ=>(x:ℂ)^(z+2)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
     (Or.inl (by simp[hK]))
   have hd3:DifferentiableAt ℂ (fun z:ℂ=>z*(z+1)*(z+2)) s:=by fun_prop
   exact ((hd1.mul hd2).div hd3 (mul_ne_zero (mul_ne_zero h0y h0z) h14)).differentiableWithinAt
  let z0:ℂ:=(σ₁:ℂ)+(-T:ℝ)*I;let w0:ℂ:=(c:ℂ)+(T:ℝ)*I;have h03:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (q6 x) z0 w0
   (by simpa[z0,w0] using hX)
  simp only[z0,w0,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,smul_eq_mul] at h03;have h0s:∫ y:ℝ in (-T)..T,q6 x ((c:ℂ)+(y:ℂ)*I) =(∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)) +I*((∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I)) -
     (∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I))):=by
   have h1:=congr_arg (fun a:ℂ=>-I*a) h03;simp only[mul_zero,mul_sub,mul_add,neg_mul,← mul_assoc,Complex.I_mul_I] at h1
   linear_combination h1
  have h17 : ‖q4 (c:ℂ)‖≤ C_ld*(Real.log 4)^9:=by
   have h4:=hzf 4 le_rfl (c:ℂ) (by
    simp only[ofReal_re]
    have:0≤ c_zf/(Real.log 4)^9:=by positivity
    linarith) (by simpa using h0b) (by simp)
   exact h4.2
  have h0m : ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ ≤ C_ld*(Real.log 4)^9+Real.log x:=by
   have h18:LSeries (fun n=>(vM n:ℂ)) (c:ℂ) =q4 (c:ℂ)+((c:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(c:ℂ)) (by simpa using h0a)
    linear_combination -h
   have h1a : ‖((c:ℂ)-1)⁻¹‖ = Real.log x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,show c-1=1/Real.log x by simp only[c];ring,abs_of_pos (by positivity),one_div,inv_inv]);rw[h18]
   calc ‖q4 (c:ℂ)+((c:ℂ)-1)⁻¹‖
       ≤ ‖q4 (c:ℂ)‖ + ‖((c:ℂ)-1)⁻¹‖:=norm_add_le _ _
     _≤ C_ld*(Real.log 4)^9+Real.log x:=by linarith
  have hO:∀ t:ℝ,‖q4 ((c:ℂ)+(t:ℂ)*I)‖ ≤ C_ld*(Real.log 4)^9+2*Real.log x:=by
   intro t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[h0a]
   rw[qb hre];have hL:=qp hre;have h0n:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   rw[h0n] at hL;have h1b : ‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖≤ Real.log x:=by
    rw[norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
     have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
     simpa[abs_of_pos (show 0< c-1 by linarith)] using this
    have h2:(‖(c:ℂ)+(t:ℂ)*I-1‖)⁻¹≤(c-1)⁻¹:=
     inv_anti₀ (by linarith) h1
    rwa[show c-1=1/Real.log x by simp only[c];ring,one_div,inv_inv] at h2
   calc ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I) -
         ((c:ℂ)+(t:ℂ)*I-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I)‖ +‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖:=norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ + Real.log x:=by gcongr
     _≤ C_ld*(Real.log 4)^9+2*Real.log x:=by linarith
  have hG:Integrable (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   let Mline:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*x^(c+2);refine ((qC (by linarith:0< c)).norm.const_mul Mline).mono' ?_
    (Eventually.of_forall fun t=>?_)
   ·
    have h0t:Continuous (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
     unfold q6;have h1:Continuous (fun t:ℝ=>q4 ((c:ℂ)+(t:ℂ)*I)):=by
      rw[continuous_iff_continuousAt];intro t;have h1c:1≤((c:ℂ)+(t:ℂ)*I).re:=by simp;linarith
      have hne:riemannZeta₁ ((c:ℂ)+(t:ℂ)*I)≠0:=by
       have hs1:(c:ℂ)+(t:ℂ)*I≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);have hζ:=riemannZeta_ne_zero_of_one_le_re h1c;intro h0;rw[riemannZeta_eq_inv_sub_mul hs1,h0,mul_zero] at hζ;exact hζ rfl
      have h0o:Continuous (fun t:ℝ=>(c:ℂ)+(t:ℂ)*I):=by fun_prop
      exact (qi hne).continuousAt.comp
       (f:=fun t:ℝ=>(c:ℂ)+(t:ℂ)*I) h0o.continuousAt
     have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=
      Continuous.cpow continuous_const (by fun_prop) (fun _=>Or.inl (by simp[hK]))
     refine (h1.mul h2).div (by fun_prop) fun t=>?_
     refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact h0t.aestronglyMeasurable
   ·
    simp only[q6,norm_div,norm_inv]
    rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,div_eq_mul_inv];have h1d:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
    have h02:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
    rw[h1d,h02];have hbn:=hO t;have hxp:0≤ x^(c+2):=Real.rpow_nonneg hK.le _;have h0f:0≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I)‖⁻¹:=
     inv_nonneg.mpr (norm_nonneg _)
    exact mR (mR hbn hxp) h0f
  have h00:∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I) =(∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in (-T)..T,q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   have hu1:Set.Iic (-T)∪Set.Ioc (-T) T=Set.Iic T:=Set.Iic_union_Ioc_eq_Iic (by linarith);have hu2:Set.Iic T∪Set.Ioi T=Set.univ:=Set.Iic_union_Ioi;have hd1:Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge ht1 ht2.1
   have hd2:Disjoint (Set.Iic T) (Set.Ioi T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge (Set.mem_Iic.mp ht1) (Set.mem_Ioi.mp ht2)
   conv_lhs=>rw[← Measure.restrict_univ (μ:=volume),← hu2]
   rw[setIntegral_union hd2 measurableSet_Ioi hG.integrableOn hG.integrableOn,← hu1,setIntegral_union hd1 measurableSet_Ioc hG.integrableOn hG.integrableOn,intervalIntegral.integral_of_le (by linarith)]
  have h0p:x^(c+2)=Real.exp 1*x^3:=by
   have h1:x^(c+2)=x^(1/Real.log x)*x^(3:ℝ):=(by rw[← Real.rpow_add hK];congr 1;simp only[c];ring);have h2:x^(1/Real.log x)=Real.exp 1:=(by rw[Real.rpow_def_of_pos hK,mul_one_div_cancel hH.ne']);rw[h1,h2]
   norm_cast
  have h0g:∀ s:ℂ,T≤|s.im|→ T^3≤ ‖s*(s+1)*(s+2)‖:=by
   intro s hs;have h1:T≤ ‖s‖:=hs.trans (Complex.abs_im_le_norm s);have h2:T≤ ‖s+1‖:=by
    have:=Complex.abs_im_le_norm (s+1);simp only[add_im,one_im,add_zero] at this
    exact hs.trans this
   have h3:T≤ ‖s+2‖:=by
    have:=Complex.abs_im_le_norm (s+2);simp only[add_im,im_ofNat,add_zero] at this
    exact hs.trans this
   rw[norm_mul,norm_mul]
   calc T^3=T*T*T:=by ring
     _≤ ‖s‖ * ‖s+1‖ * ‖s+2‖:=by gcongr
  have h04 : ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on hG.norm.integrableOn (hZ.const_mul Mtail)
           measurableSet_Ioi fun t ht=>?_
         have hV:0< t:=ho.trans ht;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((c:ℂ)+(t:ℂ)*I+2).re=c+2 by simp,h0p]
         have h02:t^3≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)‖:=by
           have h1:t≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I)
             simpa[abs_of_pos hV] using this
           have h2:t≤ ‖(c:ℂ)+(t:ℂ)*I+1‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+1)
             simpa[abs_of_pos hV] using this
           have h3:t≤ ‖(c:ℂ)+(t:ℂ)*I+2‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+2)
             simpa[abs_of_pos hV] using this
           rw[norm_mul,norm_mul]
           calc t^3=t*t*t:=by ring
             _≤ _:=by gcongr
         have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
         calc ‖q4 ((c:ℂ)+(t:ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2)‖
             ≤ Mtail/t^3:=by
               refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO t;simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
               nlinarith
           _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h05 : ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have h1e:∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖ =∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=(by rw[← integral_comp_neg_Ioi]);have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _ = ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=h1e
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on ?_ (hZ.const_mul Mtail) measurableSet_Ioi fun t ht=>?_
         ·
           have h1:Integrable (fun t:ℝ =>‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖):=by
             simpa using hG.norm.comp_neg
           exact h1.integrableOn
         ·
           have hV:0< t:=ho.trans ht
           simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
             show ((c:ℂ)+((-t:ℝ):ℂ)*I+2).re=c+2 by simp,h0p]
           have h02:t^3≤ ‖((c:ℂ)+((-t:ℝ):ℂ)*I) *((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖:=by
             have h1:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I)
               simpa[abs_neg,abs_of_pos hV] using this
             have h2:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+1‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+1)
               simpa[abs_neg,abs_of_pos hV] using this
             have h3:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+2‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+2)
               simpa[abs_neg,abs_of_pos hV] using this
             rw[norm_mul,norm_mul]
             calc t^3=t*t*t:=by ring
               _≤ _:=by gcongr
           have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
           calc ‖q4 ((c:ℂ)+((-t:ℝ):ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+((-t:ℝ):ℂ)*I)*((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖
               ≤ Mtail/t^3:=by
                 refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO (-t);simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
                 nlinarith
             _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h0d:∀ ε : ℝ,|ε| = T → ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
   intro ε hε;have h1h:|c - σ₁|≤1:=by
    rw[abs_of_pos (by linarith)]
    have:1/Real.log x≤1/4:=by rw[div_le_div_iff₀ hH (by norm_num)];linarith
    linarith
   have h0q:∀ σ∈Set.uIoc σ₁ c,‖q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
    intro σ hσ;rw[Set.uIoc_of_le hσ1_lt_c.le] at hσ;have h0r:(σ : ℂ)+(ε : ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp;exact ⟨hσ.1.le,hσ.2⟩,by simp;exact abs_le.mp hε.le⟩
    have hld:=(hW _ h0r).2;have h02:=h0g ((σ : ℂ)+(ε : ℂ)*I) (by simp[hε]);have h1f : ‖(x:ℂ)^((σ : ℂ)+(ε : ℂ)*I+2)‖≤ Real.exp 1*x^3:=by
     rw[Complex.norm_cpow_eq_rpow_re_of_pos hK,
      show ((σ : ℂ)+(ε : ℂ)*I+2).re = σ + 2 by simp,← h0p]
     exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith[hσ.2])
    simp only[q6,norm_div];rw[norm_mul,show C_ld*u^9*Real.exp 1*x^3 =(C_ld*u^9)*(Real.exp 1*x^3) by ring];exact div_le_div₀ (by positivity)
     (mul_le_mul hld h1f (norm_nonneg _) (by positivity))
     (by positivity) h02
   calc ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖
       ≤ (C_ld*u^9*Real.exp 1*x^3/T^3)*|c - σ₁|:=
         intervalIntegral.norm_integral_le_of_norm_le_const h0q
     _≤(C_ld*u^9*Real.exp 1*x^3/T^3)*1:=by gcongr
     _=C_ld*u^9*Real.exp 1*x^3/T^3:=mul_one _
  have h0u : ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖ ≤ C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
   have hxσ1:x^(σ₁+2)=x^3*Real.exp (-c_zf*u^2):=by
    have h1:x^(σ₁+2)=x^(3:ℝ)*x^(-c_zf/u^9):=(by rw[← Real.rpow_add hK];congr 1;simp only[σ₁];ring);have h2:x^(-c_zf/u^9)=Real.exp (-c_zf*u^2):=(by rw[Real.rpow_def_of_pos hK];congr 1;rw[← h0x];field_simp[h0k.ne']);rw[h1,h2];norm_cast
   have h06:∀ y:ℝ,(3/4:ℝ)*(1+y^2) ≤ ‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖:=by
    intro y;have h0:3/4≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖:=by
     have:=Complex.abs_re_le_norm ((σ₁:ℂ)+(y:ℂ)*I)
     exact hσ1_ge.trans (by simpa[abs_of_pos (show 0< σ₁ by linarith)] using this)
    have h1:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,one_re,add_im,mul_im,mul_one,zero_add,one_im];nlinarith only [hσ1_ge]);have h2:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,re_ofNat,add_im,mul_im,mul_one,zero_add,im_ofNat];nlinarith only [hσ1_ge]);rw[norm_mul,norm_mul];have hsq:1+y^2≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖ *‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=by
     calc 1+y^2=Real.sqrt (1+y^2)*Real.sqrt (1+y^2):=
           (Real.mul_self_sqrt (by positivity)).symm
       _≤ _:=mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    calc (3/4:ℝ)*(1+y^2)
        ≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖ *(‖(σ₁:ℂ)+(y:ℂ)*I+1‖ * ‖(σ₁:ℂ)+(y:ℂ)*I+2‖):=
          mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
      _=_:=by ring
   let Mleft:ℝ:=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2));have h07:IntervalIntegrable
     (fun y:ℝ=>‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖) volume (-T) T:=by
    apply ContinuousOn.intervalIntegrable;refine ContinuousOn.norm ?_
    have h0v:ContinuousOn (fun y:ℝ=>(σ₁:ℂ)+(y:ℂ)*I) (Set.uIcc (-T) T):=(by fun_prop);refine hX.continuousOn.comp h0v fun y hy=>?_
    rw[Set.uIcc_of_le hσ1_lt_c.le];exact ⟨by simp[hσ1_lt_c.le],by simpa using hy⟩
   have h08:IntervalIntegrable (fun y:ℝ=>Mleft*((4/3:ℝ)*(1+y^2)⁻¹)) volume (-T) T:=
    ((integrable_inv_one_add_sq.const_mul (4/3:ℝ)).const_mul Mleft).intervalIntegrable
   have h0w:∫ y:ℝ in (-T)..T,(1+y^2)⁻¹≤π:=by
    rw[intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y:ℝ in Set.Ioc (-T) T,(1+y^2)⁻¹
        ≤ ∫ y:ℝ,(1+y^2)⁻¹:=
          setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _=>by positivity)
      _ = π:=integral_univ_inv_one_add_sq
   calc ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖
       ≤ ∫ y:ℝ in (-T)..T,‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖:=
         intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _≤∫ y:ℝ in (-T)..T,Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
         refine intervalIntegral.integral_mono_on (by linarith) h07 h08 fun y hy=>?_
         have h0r:(σ₁:ℂ)+(y:ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=(by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp[hσ1_lt_c.le],by simp;exact hy⟩);have hld:=(hW _ h0r).2;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((σ₁:ℂ)+(y:ℂ)*I+2).re = σ₁+2 by simp,hxσ1]
         calc ‖q4 ((σ₁:ℂ)+(y:ℂ)*I)‖ *(x^3*Real.exp (-c_zf*u^2)) /‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖
             ≤ Mleft/((3/4:ℝ)*(1+y^2)):=
               div_le_div₀ (by positivity)
                 (mR hld (by positivity))
                 (by positivity) (h06 y)
           _=Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
               have h1y:1+y^2≠0:=by positivity
               field_simp[h1y]
     _=Mleft*(4/3:ℝ) * ∫ y:ℝ in (-T)..T,(1+y^2)⁻¹:=by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring
     _≤ Mleft*(4/3:ℝ) * π:=by gcongr
     _=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by simp only[Mleft];ring
  rw[h00,h0s];have hA:=h0d (-T) (by simp[abs_of_pos ho]);have hB:=h0d T (by simp[abs_of_pos ho]);let v1:=∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I);let v2:=∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I);let v3:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I);let v4:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I);let v5:=∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I);have h1 : ‖v1+(v2+I*(v3-v4))+v5‖≤ ‖v1‖ + ‖v5‖ + ‖v2‖ + ‖v3‖ + ‖v4‖:=by
   have hI : ‖I*(v3-v4)‖≤ ‖v3‖ + ‖v4‖:=(by rw[norm_mul,Complex.norm_I,one_mul];exact norm_sub_le _ _);have ha : ‖v1+(v2+I*(v3-v4))+v5‖ ≤ ‖v1+(v2+I*(v3-v4))‖ + ‖v5‖:=norm_add_le _ _;have hb : ‖v1+(v2+I*(v3-v4))‖≤ ‖v1‖ + ‖v2+I*(v3-v4)‖:=
    norm_add_le _ _
   have hc : ‖v2+I*(v3-v4)‖≤ ‖v2‖ + ‖I*(v3-v4)‖:=norm_add_le _ _;linarith only [hI,ha,hb,hc]
  have h2t:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) +(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) =(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2:=by ring
  change ‖v1+(v2+I*(v3-v4))+v5‖≤ _;linarith only [h1,h04,h05,hA,hB,h0u,h2t]

lemma zK
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ B:ℝ,0< B∧∀ x:ℝ,2≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B*x^3/(Real.log x)^33:=by
 obtain ⟨c_zf,C_ld,hc_pos,hc_le,hC_pos,hzf⟩:=hZF;obtain ⟨K363,hK363_pos,hK363⟩:=qq 363;obtain ⟨K186,hK186_pos,hK186⟩:=qq 186;obtain ⟨K33,hK33_pos,hK33⟩:=qq 33;obtain ⟨K11,hK11_pos,hK11⟩:=qq 11;obtain ⟨K9,hK9_pos,hK9⟩:=qq 9;let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0a:2≤ X0:=by
  have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
  have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
  exact h2.trans (Real.exp_le_exp.mpr h1)
 have hV:∃ B_big:ℝ,0< B_big∧∀ x:ℝ,X0≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B_big*x^3/(Real.log x)^33:=by
  let B1:ℝ:=(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363;let B2:ℝ:=2*C_ld*K9*Real.exp 1*K363;let B3:ℝ:=C_ld*(4 * π/3)*(K186/c_zf^186);let B4:ℝ:=K33;let B_big:ℝ:=B1+B2+B3+B4;refine ⟨B_big,by positivity,?_⟩;intro x hxX0;have hx2:2≤ x:=h0a.trans hxX0;have hx1:1≤ x:=by linarith
  have hG:0< x:=by linarith
  have hW:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have ho:0< Real.log x:=by linarith
  let u:ℝ:=(Real.log x)^((1:ℝ)/11);have h0b:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) hW (by positivity)
  have hH:0< u:=by linarith
  have h0k:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul ho.le];norm_num);have h0l:u^(363:ℕ)=(Real.log x)^33:=by
   have h1:(363:ℕ)=11*33:=by norm_num
   rw[h1,pow_mul,h0k]
  let T:ℝ:=Real.exp u;have h0s:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0b)
  have h0c:0< T:=by linarith
  let c:ℝ:=1+1/Real.log x;have h0d:1< c:=by simp only[c];linarith[div_pos one_pos ho]
  have hK:=j1 hc_pos hc_le hC_pos hzf hxX0;dsimp only at hK;have hX:Real.exp (-u)≤ K363/(Real.log x)^33:=(by rw[← h0l];exact hK363 hH);have h0e:Real.log x/T≤ K11:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h11:=hK11 hH;rw[h0k] at h11
   calc Real.log x*Real.exp (-u)≤ Real.log x*(K11/Real.log x):=by gcongr
     _=K11:=mul_div_cancel₀ _ ho.ne'
  have h0j:u^9/T≤ K9:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h9:=hK9 hH
   calc u^9*Real.exp (-u)≤ u^9*(K9/u^9):=by gcongr
     _=K9:=mul_div_cancel₀ _ (pow_pos hH 9).ne'
  have hO:|z2 x-(1/6:ℝ)*(x-1)^3| =‖(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[← j5 h0d hx1,Complex.norm_real,Real.norm_eq_abs])
  have hY : ‖(2 * π : ℂ)⁻¹‖≤1:=(by rw[norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];exact inv_le_one_of_one_le₀ (by linarith[Real.two_le_pi]));have h06:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 ≤ (C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h1:(C_ld*(Real.log 4)^9+2*Real.log x)/T ≤ C_ld*(Real.log 4)^9+2*K11:=by
    rw[add_div];have ha:C_ld*(Real.log 4)^9/T≤ C_ld*(Real.log 4)^9:=
     div_le_self (by positivity) (by linarith)
    have hb:2*Real.log x/T≤2*K11:=(by rw[mul_div_assoc];linarith);linarith
   calc (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2
       = ((C_ld*(Real.log 4)^9+2*Real.log x)/T)*(1/T)*(Real.exp 1*x^3):=by ring
     _≤(C_ld*(Real.log 4)^9+2*K11)*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h07:2*(C_ld*u^9*Real.exp 1*x^3/T^3) ≤ 2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h0o:1/T^2≤ K363/(Real.log x)^33:=by
    calc 1/T^2=(1/T)*(1/T):=by ring
      _≤(1/T)*1:=by gcongr;rw[div_le_one h0c];linarith
      _=1/T:=mul_one _
      _≤ K363/(Real.log x)^33:=hZ
   calc 2*(C_ld*u^9*Real.exp 1*x^3/T^3)
       = 2*C_ld*(u^9/T)*(1/T^2)*(Real.exp 1*x^3):=by ring
     _≤2*C_ld*K9*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h08:C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3) ≤ C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=by
   have h0t:=hK186 (show 0< c_zf*u^2 by positivity);rw[show -(c_zf*u^2)=-c_zf*u^2 by ring] at h0t;have h0f:u^9*(K186/(c_zf*u^2)^186) =(K186/c_zf^186)/(Real.log x)^33:=by
    rw[← h0l,mul_pow,← pow_mul];have h0u:2*186=363+9:=by norm_num
    rw[h0u,pow_add];have h0g:u^9≠0:=(pow_pos hH 9).ne';have h00:u^363≠0:=(pow_pos hH 363).ne';have h02:c_zf^186≠0:=(pow_pos hc_pos 186).ne';field_simp[h0g,h00,h02]
   calc C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3)
       ≤ C_ld*u^9*(x^3*(K186/(c_zf*u^2)^186)) *(4 * π/3):=by gcongr
     _=C_ld*(4 * π/3)*(u^9*(K186/(c_zf*u^2)^186)) *x^3:=by ring
     _=C_ld*(4 * π/3)*((K186/c_zf^186)/(Real.log x)^33) *x^3:=by rw[h0f]
     _=_:=by ring
  have h0h:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3| ≤ K33*x^3/(Real.log x)^33:=by
   have h1:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|≤ x^2:=(by rw[abs_le];constructor <;> nlinarith only [hx2]);have h2:1/x≤ K33/(Real.log x)^33:=(by have h33:=hK33 ho;rwa[Real.exp_neg,Real.exp_log hG,← one_div] at h33)
   calc |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|
       ≤ x^2:=h1
     _=x^3*(1/x):=by field_simp[hG.ne']
     _≤ x^3*(K33/(Real.log x)^33):=by gcongr
     _=K33*x^3/(Real.log x)^33:=by ring
  have h0v:|z2 x-(1/6:ℝ)*x^3| ≤
    |z2 x-(1/6:ℝ)*(x-1)^3| + |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|:=by
   have:=abs_add_le (z2 x-(1/6:ℝ)*(x-1)^3) ((1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3)
   simpa using this
  have h0i:|z2 x-(1/6:ℝ)*(x-1)^3| ≤ ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[hO,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hY)
  have h03:(B1*x^3/(Real.log x)^33)+(B2*x^3/(Real.log x)^33) +(B3*x^3/(Real.log x)^33)+(B4*x^3/(Real.log x)^33) =B_big*x^3/(Real.log x)^33:=(by simp only[B_big];ring);have h1:B1*x^3/(Real.log x)^33 =(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=rfl;have h2:B2*x^3/(Real.log x)^33 =2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=rfl;have h3:B3*x^3/(Real.log x)^33 =C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=rfl;have h4:B4*x^3/(Real.log x)^33 =K33*x^3/(Real.log x)^33:=rfl;linarith only [h0v,h0i,hK,h06,h07,h08,h0h,h03,h1,h2,h3,h4]
 obtain ⟨B_big,hB_big_pos,hbig⟩:=hV;let B_small:ℝ:=(3*(Real.log 4)+1)*((2:ℝ)^11)^33;refine ⟨max B_big B_small,lt_of_lt_of_le hB_big_pos (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxX0:X0≤ x
 ·
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ B_big*x^3/(Real.log x)^33:=hbig x hxX0
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_left B_big B_small) (by positivity))
          (by positivity)
 ·
  push Not at hxX0
  have h04:Real.log x≤(2:ℝ)^11:=by
   have:=lL hG hxX0.le
   simpa[X0] using this
  have h05:0≤ z2 x:=by
   refine Finset.sum_nonneg fun n _=>?_
   have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;positivity
  have h0m:z2 x≤(1/2:ℝ)*x^2*Chebyshev.psi x:=by
   calc z2 x
       ≤ ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*x^2:=by
         refine Finset.sum_le_sum fun n hn=>?_
         have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;have hsq:(x-(n:ℝ))^2≤ x^2:=by nlinarith
         have h0:0≤(1/2:ℝ)*vM n:=by positivity
         exact mL hsq h0
     _=(1/2:ℝ)*x^2 * ∑ n∈Finset.Icc 1 (Nat.floor x),vM n:=by
         rw[Finset.mul_sum];refine Finset.sum_congr rfl fun n _=>by ring
     _=(1/2:ℝ)*x^2*Chebyshev.psi x:=by congr 1
  have h0p:Chebyshev.psi x≤6*Real.log 4*x:=by
   have h1:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h2:=Chebyshev.theta_le_log4_mul_x hG.le;have h3:Chebyshev.psi x≤ Chebyshev.theta x+2*Real.sqrt x*Real.log x:=(by linarith[(abs_le.mp h1).2]);have hsq:Real.sqrt x*Real.log x≤2*x:=by
    have hl:Real.log x≤2*Real.sqrt x:=by
     have h:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hG);have h0q:Real.log x=2*Real.log (Real.sqrt x):=(by rw[Real.log_sqrt hG.le];ring);linarith
    nlinarith[Real.mul_self_sqrt hG.le,Real.sqrt_nonneg x]
   have h0n:1≤ Real.log 4:=(by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]);nlinarith
  have h09:|z2 x-(1/6:ℝ)*x^3|≤(3*Real.log 4+1)*x^3:=by
   rw[abs_le];constructor
   · nlinarith[h05,Real.log_pos (by norm_num:(1:ℝ)<4)]
   · nlinarith
  have h0r:(Real.log x)^33≤((2:ℝ)^11)^33:=
   pL ho.le h04 33
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ (3*Real.log 4+1)*x^3:=h09
    _=(3*Real.log 4+1)*(Real.log x)^33*x^3/(Real.log x)^33:=by field_simp[ho.ne']
    _≤ B_small*x^3/(Real.log x)^33:=by simp only[B_small];gcongr
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_right B_big B_small) (by positivity))
          (by positivity)

lemma zg {x h:ℝ} (hx:0≤ x) (hh:0< h) :
  h^2*Chebyshev.psi x≤ z2 (x+2*h)-2*z2 (x+h)+z2 x ∧z2 (x+2*h)-2*z2 (x+h)+z2 x≤ h^2*Chebyshev.psi (x+2*h):=by
 let N:ℕ:=Nat.floor (x+2*h);have hV:Nat.floor x≤ N:=Nat.floor_mono (by linarith);have hW:Nat.floor (x+h)≤ N:=Nat.floor_mono (by linarith);have ho:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → z2 y = ∑ n∈Finset.Icc 1 N,vM n *(if (n:ℝ)≤ y then (1/2:ℝ)*(y-(n:ℝ))^2 else 0):=by
  intro y hy hfl;unfold z2;have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[ho (x+2*h) (by linarith) le_rfl,ho (x+h) (by linarith) hW,ho x hx hV,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib];have hG:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → h^2*Chebyshev.psi y = ∑ n∈Finset.Icc 1 N,vM n*(if (n:ℝ)≤ y then h^2 else 0):=by
  intro y hy hfl;unfold Chebyshev.psi;have hX:Finset.Ioc 0 (Nat.floor y)=Finset.Icc 1 (Nat.floor y):=by ext n;simp only[Finset.mem_Ioc,Finset.mem_Icc];omega
  rw[hX,Finset.mul_sum];have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[hG x hx hV,hG (x+2*h) (by linarith) le_rfl];constructor
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith

lemma zR
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ C_pnt:ℝ,0< C_pnt∧∀ x:ℝ,2≤ x →
   |Chebyshev.theta x-x|≤ C_pnt*x/(Real.log x)^10:=by
 obtain ⟨B,hB_pos,hpsi2⟩:=zK hZF;have hV:∃ C_psi:ℝ,0< C_psi∧∀ x:ℝ,Real.exp 2≤ x →
   |Chebyshev.psi x-x|≤ C_psi*x/(Real.log x)^11:=by
  let C_psi:ℝ:=1+1000*B;refine ⟨C_psi,by positivity,?_⟩;intro x hx;have hG:0< x:=lt_of_lt_of_le (eP 2) hx;have hO:2≤ Real.log x:=(by have:=lL (eP 2) hx;simpa using this);have ho:0< Real.log x:=by linarith
  have hx2:2≤ x:=by
   have h1:(2:ℝ)≤ Real.exp 2:=by linarith[aE (2:ℝ)]
   exact h1.trans hx
  let h:ℝ:=x/(Real.log x)^11;have h03:0< h:=by positivity
  have h0h:(2:ℝ)^11≤(Real.log x)^11:=
   pL (by norm_num) hO 11
  have h0y:h≤ x/2048:=(by simp only[h];exact dL hG.le (by norm_num) (by linarith[show (2:ℝ)^11=2048 by norm_num]));have hH:∀ a b:ℝ,(1/6:ℝ)*(a+2*b)^3-2*((1/6:ℝ)*(a+b)^3)+(1/6:ℝ)*a^3 =b^2*(a+b):=(by intro a b;ring);have hup:Chebyshev.psi x≤ x+C_psi*x/(Real.log x)^11:=by
   have hd:=(zg hG.le h03).1;have he0:=hpsi2 x hx2;have he1:=hpsi2 (x+h) (by linarith);have he2:=hpsi2 (x+2*h) (by linarith);have h0c:(Real.log x)^33≤(Real.log (x+h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0d:(Real.log x)^33≤(Real.log (x+2*h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0s:x+h≤2*x:=by linarith
   have h0p:x+2*h≤2*x:=by linarith
   have hb0:z2 x-(1/6:ℝ)*x^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 x-(1/6:ℝ)*x^3≤|z2 x-(1/6:ℝ)*x^3|:=le_abs_self _
      _≤ B*x^3/(Real.log x)^33:=he0
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr;linarith
   have hb1 : -((z2 (x+h)-(1/6:ℝ)*(x+h)^3))≤ B*(2*x)^3/(Real.log x)^33:=by
    calc -(z2 (x+h)-(1/6:ℝ)*(x+h)^3)
        ≤ |z2 (x+h)-(1/6:ℝ)*(x+h)^3|:=neg_le_abs _
      _≤ B*(x+h)^3/(Real.log (x+h))^33:=he1
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have hb2:z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3
        ≤ |z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3|:=le_abs_self _
      _≤ B*(x+2*h)^3/(Real.log (x+2*h))^33:=he2
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have h04:h^2*Chebyshev.psi x≤ h^2*(x+h)+4*(B*(2*x)^3/(Real.log x)^33):=(by have hcd:=hH x h;linarith);have h0e:4*(B*(2*x)^3/(Real.log x)^33)=h^2*(32*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h04;have hK:Chebyshev.psi x≤(x+h)+32*B*x/(Real.log x)^11:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 32*B*x/(Real.log x)^11=32*(B*x/(Real.log x)^11) by ring]
  have hlo:x-C_psi*x/(Real.log x)^11≤ Chebyshev.psi x:=by
   let y:ℝ:=x-2*h;have hW:x/2≤ y:=by simp only[y];linarith
   have h0f:2≤ y:=by
    have h4:(4:ℝ)≤ Real.exp 2:=by
     have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
     have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
     rw[hsq];nlinarith
    linarith
   have hX:0< y:=by linarith
   have h0k:(1/2:ℝ)*Real.log x≤ Real.log y:=by
    have h0z:Real.log 2≤(1/2:ℝ)*Real.log x:=by
     have h1a:Real.log 2≤1:=(by rw[Real.log_le_iff_le_exp (by norm_num)];linarith[aE (1:ℝ)]);linarith
    calc (1/2:ℝ)*Real.log x≤ Real.log x-Real.log 2:=by linarith
      _=Real.log (x/2):=(Real.log_div hG.ne' (by norm_num)).symm
      _≤ Real.log y:=lL (by positivity) hW
   have hZ:0< Real.log y:=by linarith
   have h08:x/Real.exp (1/5)≤ y:=by
    have h05:(1:ℝ)/Real.exp (1/5)≤1-1/100:=by
     rw[div_le_iff₀ (eP _)];have h1:(1:ℝ)+1/5≤ Real.exp (1/5):=by linarith[aE ((1:ℝ)/5)]
     linarith
    have h14:x/Real.exp (1/5)≤(1-1/100)*x:=(by rw[div_eq_mul_inv,mul_comm];exact mR (by simpa[one_div] using h05) hG.le);simp only[y];linarith
   have h00:(9/10:ℝ)*Real.log x≤ Real.log y:=by
    have h1:Real.log (x/Real.exp (1/5))=Real.log x-1/5:=(by rw[Real.log_div hG.ne' (eP _).ne',Real.log_exp])
    calc (9/10:ℝ)*Real.log x≤ Real.log x-1/5:=by linarith
      _=Real.log (x/Real.exp (1/5)):=h1.symm
      _≤ Real.log y:=lL (by positivity) h08
   have h0t:((9/10:ℝ)^33)*(Real.log x)^33≤(Real.log y)^33:=(by rw[← mul_pow];exact pL (by positivity) h00 33);have h0q:(1/40:ℝ)≤(9/10:ℝ)^33:=by norm_num
   have hY:∀ z:ℝ,y≤ z→ z≤ x → B*z^3/(Real.log z)^33≤40*B*x^3/(Real.log x)^33:=by
    intro z hzy hzx;have h17:(Real.log y)^33≤(Real.log z)^33:=
     pL hZ.le (lL hX hzy) 33
    have h0u:(1/40:ℝ)*(Real.log x)^33≤(Real.log z)^33:=by
     have:(1/40:ℝ)*(Real.log x)^33≤((9/10:ℝ)^33)*(Real.log x)^33:=by gcongr
     linarith
    have hz0:0≤ z:=hX.le.trans hzy
    calc B*z^3/(Real.log z)^33
        ≤ B*x^3/((1/40:ℝ)*(Real.log x)^33):=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h0u
      _=40*B*x^3/(Real.log x)^33:=by ring
   have hd:=(zg hX.le h03).2;have h0l:y+2*h=x:=by simp only[y];ring
   rw[h0l] at hd;have he0:=(hpsi2 y h0f).trans (hY y le_rfl (by simp only[y];linarith));have he1:=(hpsi2 (y+h) (by linarith)).trans (hY (y+h) (by linarith) (by simp only[y];linarith));have he2:=(hpsi2 x hx2).trans (hY x (by simp only[y];linarith) le_rfl);have hb0 : -(z2 y-(1/6:ℝ)*y^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he0
   have hb1:z2 (y+h)-(1/6:ℝ)*(y+h)^3≤40*B*x^3/(Real.log x)^33:=
    (le_abs_self _).trans he1
   have hb2 : -(z2 x-(1/6:ℝ)*x^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he2
   have hcd:=hH y h;rw[h0l] at hcd;have h06:h^2*(y+h)-4*(40*B*x^3/(Real.log x)^33) ≤ h^2*Chebyshev.psi x:=by linarith
   have h0e:4*(40*B*x^3/(Real.log x)^33)=h^2*(160*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h06;have hK:(y+h)-160*B*x/(Real.log x)^11≤ Chebyshev.psi x:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   have hyh:y+h=x-h:=by simp only[y];ring
   rw[hyh] at hK;simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 160*B*x/(Real.log x)^11=160*(B*x/(Real.log x)^11) by ring]
  rw[abs_le];exact ⟨by linarith,by linarith⟩
 obtain ⟨C_psi,hC_psi_pos,hpsi_big⟩:=hV;let K22:ℝ:=((22:ℕ).factorial:ℝ);let C_theta_big:ℝ:=C_psi+2*(2^22*K22);let C_theta_small:ℝ:=(Real.log 4+1)*2^10;refine ⟨max C_theta_big C_theta_small,lt_of_lt_of_le (by positivity:0< C_theta_big) (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxe2:Real.exp 2≤ x
 ·
  have hO:2≤ Real.log x:=by
   have:=lL (eP 2) hxe2;simpa using this
  have hp:=hpsi_big x hxe2;have h18:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h0b:2*Real.sqrt x*Real.log x ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
   have h22:=qU (show 0<(1/2:ℝ)*Real.log x by positivity) 22;have h09:Real.exp (-((1/2:ℝ)*Real.log x))=Real.sqrt x/x:=by
    have h0m:(0:ℝ)< x^((1/2:ℝ)):=Real.rpow_pos_of_pos hG _;have h07:x^((1/2:ℝ))*x^((1/2:ℝ))=x:=(by rw[← Real.rpow_add hG];norm_num);have h0a:x^((1/2:ℝ))/x=(x^((1/2:ℝ)))⁻¹:=(by field_simp[hG.ne',h0m.ne'];rw[sq];exact h07);rw[Real.sqrt_eq_rpow,show -((1/2:ℝ)*Real.log x)=Real.log x*(-(1/2:ℝ)) by ring,← Real.rpow_def_of_pos hG,Real.rpow_neg hG.le,h0a]
   rw[h09] at h22;have h0g:((1/2:ℝ)*Real.log x)^22=(Real.log x)^22/2^22:=by ring
   rw[h0g] at h22;have h0v:Real.sqrt x/x≤2^22*K22/(Real.log x)^22:=by
    calc Real.sqrt x/x≤ K22/((Real.log x)^22/2^22):=h22
      _=2^22*K22/(Real.log x)^22:=by ring
   have h1b:=mR h0v (show 0≤2*x*Real.log x by positivity);have h1c:Real.sqrt x/x*(2*x*Real.log x)=2*Real.sqrt x*Real.log x:=(by field_simp[hG.ne']);have h1d:2^22*K22/(Real.log x)^22*(2*x*Real.log x) ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
    have h1:2^22*K22/(Real.log x)^22*(2*x*Real.log x) =2*(2^22*K22)*x/(Real.log x)^21:=by
     have h0w:(Real.log x)^22=(Real.log x)^21*Real.log x:=by ring
     rw[h0w];field_simp[ho.ne']
    rw[h1];have h0n:(Real.log x)^10≤(Real.log x)^21:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0n
   linarith
  have h0r:C_psi*x/(Real.log x)^11≤ C_psi*x/(Real.log x)^10:=(by have h0o:(Real.log x)^10≤(Real.log x)^11:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0o);have h1e:|Chebyshev.theta x-x|≤|Chebyshev.psi x-x| + |Chebyshev.psi x-Chebyshev.theta x|:=by
   have h1:Chebyshev.theta x-x=(Chebyshev.psi x-x)-(Chebyshev.psi x-Chebyshev.theta x):=by ring
   rw[h1];exact abs_sub _ _
  calc |Chebyshev.theta x-x|
      ≤ C_psi*x/(Real.log x)^10+2*(2^22*K22)*x/(Real.log x)^10:=by linarith
    _=C_theta_big*x/(Real.log x)^10:=by simp only[C_theta_big];ring
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_left _ _
 ·
  push Not at hxe2
  have h02:Real.log x≤2:=(by have:=lL hG hxe2.le;simpa using this);have h0i:0≤ Chebyshev.theta x:=Chebyshev.theta_nonneg x;have h0j:Chebyshev.theta x≤ Real.log 4*x:=Chebyshev.theta_le_log4_mul_x hG.le;have h0x:|Chebyshev.theta x-x|≤(Real.log 4+1)*x:=by
   rw[abs_le];constructor
   · nlinarith[Real.log_pos (by norm_num:(1:ℝ)<4)]
   · linarith
  have h1f:(Real.log x)^10≤2^10:=pL ho.le h02 10
  calc |Chebyshev.theta x-x|
      ≤ (Real.log 4+1)*x:=h0x
    _=(Real.log 4+1)*(Real.log x)^10*x/(Real.log x)^10:=by field_simp[ho.ne']
    _≤ C_theta_small*x/(Real.log x)^10:=by simp only[C_theta_small];gcongr
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_right _ _
end P2
end Erdos1100H1Proof
end Erdos1100QuantPNT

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
      |psiErr N| ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  obtain ⟨C_pnt, hCpnt, hpnt⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  refine ⟨C_pnt + 2, by positivity, ?_⟩
  have hlo := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hloN : ∀ᶠ N : ℕ in atTop,
      ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖((N : ℝ)) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [eventually_ge_atTop 3, hloN] with N hN hsmall
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpsi_eq : psiNat N = Chebyshev.psi (N : ℝ) := by
    unfold psiNat
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  unfold psiErr
  rw [hpsi_eq]
  have htheta := hpnt (N : ℝ) hN2
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hN1
  have hlog_pow : (Real.log (N : ℝ)) ^ 5 ≤ (Real.log (N : ℝ)) ^ 10 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have htheta5 : |Chebyshev.theta (N : ℝ) - (N : ℝ)| ≤ C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 :=
    htheta.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_pow)
  have hsmall' : (Real.log (N : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 : ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ = (Real.log (N : ℝ)) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : ‖((N : ℝ)) ^ (1 / 2 : ℝ)‖ = Real.sqrt (N : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), ← Real.sqrt_eq_rpow]
    rwa [h1, h2] at hsmall
  have hdiff5 : |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| ≤
      2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    refine hdiff.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hpow6 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 6 := by ring
    calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5
        = 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 6 := by rw [mul_assoc, hpow6]
      _ ≤ 2 * Real.sqrt (N : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
      _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by ring
      _ = (N : ℝ) := hsq
      _ ≤ 2 * (N : ℝ) := by linarith
  have htri : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
      |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| + |Chebyshev.theta (N : ℝ) - (N : ℝ)| := by
    have : Chebyshev.psi (N : ℝ) - (N : ℝ) =
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) + (Chebyshev.theta (N : ℝ) - (N : ℝ)) := by
      ring
    rw [this]
    exact abs_add_le _ _
  calc |Chebyshev.psi (N : ℝ) - (N : ℝ)|
      ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 + C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
        linarith
    _ = (C_pnt + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring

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
open Filter
open scoped Topology

theorem gSum_rate : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |gSum n| * Real.log n ^ 4 ≤ C :=
  gSum_rate_of_gain local_gain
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
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def remLog (N k : ℕ) : ℝ := Real.log N - Real.log k - Real.log (N/k : ℕ)

lemma rem_bound {N k : ℕ} (hk : 1 ≤ k) (h : k ≤ N) : |remLog N k| ≤ 1 := by
  obtain ⟨h1,h2⟩ := quotient_log hk h
  rw [remLog, abs_of_nonneg h1]
  have hj : (1:ℝ) ≤ ((N/k:ℕ):ℝ) := by exact_mod_cast Nat.div_pos h hk
  exact h2.trans ((div_le_one (by linarith)).mpr hj)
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
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open MeasureTheory

def cap (t : ℝ) := ⌊Real.exp t⌋₊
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

def harmonicRow (g t : ℕ) := ∑ r ∈ Icc 1 t, (μ (g*r):ℝ)/r

def components (g t : ℕ) := (Icc 1 t).filter (· ∈ Nat.factoredNumbers g.primeFactors)

lemma harmonic_expand {g : ℕ} (hg : 0 < g) (t : ℕ) :
    harmonicRow g t = (μ g:ℝ) * ∑ h ∈ components g t, gSum (t/h)/h := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f:=fun r => (μ (g*r):ℝ))
    (g:=fun m => if m ∈ Nat.factoredNumbers g.primeFactors then (μ g:ℝ) else 0)).mp
    (supported_identity hg)
  let F := fun h r : ℕ => if h ∈ Nat.factoredNumbers g.primeFactors then
      (μ g:ℝ) * ((μ r:ℝ) / r / h) else 0
  have he : harmonicRow g t = ∑ m ∈ Icc 1 t, ∑ d ∈ m.divisors, F d (m/d) := by
    apply sum_congr rfl
    intro m hm
    rw [← h m (mem_Icc.mp hm).1, Nat.sum_divisorsAntidiagonal' (fun r d =>
      (μ r:ℝ) * (if d ∈ Nat.factoredNumbers g.primeFactors then (μ g:ℝ) else 0)),sum_div]
    apply sum_congr rfl
    intro d hd
    unfold F
    split
    next _ =>
      rw [div_div,← Nat.cast_mul, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
      ring
    · ring
  rw [he,TwinMain.hyperbola,components,sum_filter,mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∈ Nat.factoredNumbers g.primeFactors
  · simp only [F,if_pos hd,gSum,Finset.sum_div,mul_sum]
  · simp [F,hd]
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

lemma weighted_square {ι : Type*} (s : Finset ι) (f w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, f i * w i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, (f i)^2 * w i := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => f i * Real.sqrt (w i))
  have he : ∀ i, Real.sqrt (w i) * (f i * Real.sqrt (w i)) = f i * w i := by
    intro i
    rw [mul_left_comm,← sq, Real.sq_sqrt (hw i)]
  simpa only [he, mul_pow, Real.sq_sqrt (hw _)] using h
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open HLTypeIbTail

lemma recover {g h t : ℕ} (hg : Squarefree g) (hh : h ∈ components g t) :
    ∏ p ∈ (g*h).primeFactors,p = g := by
  obtain ⟨hh,hs⟩ := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp (mem_filter.mp hh).2
  rw [Nat.primeFactors_mul hg.ne_zero hh,union_eq_left.mpr hs,
    Nat.prod_primeFactors_of_squarefree hg]
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinUpper

def partialMu (a t : ℕ) : ℝ :=
  ∑ r ∈ a.divisors with r ≤ t, (μ r:ℝ)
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
namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

lemma twice_valid (hd : valid d) : μ (2*d) = -μ d := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_two_left.mpr hd.1),
    moebius_apply_prime Nat.prime_two,neg_one_mul]

lemma twice_invalid (hd : ¬valid d) : μ (2*d) = 0 := by
  refine moebius_eq_zero_of_not_squarefree fun hs => ?_
  exact hd ⟨Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hs),hs.of_mul_right⟩
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinSelberg (corr corr_mul corr_one corr_prime corr_summable diagonal_prime)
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
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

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
end
end TwinDual
end

section
namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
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
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}

lemma shift_odd (hn : Odd n) : Odd (n+2) := hn.add_even (by decide)

lemma support_size (t : ℝ) : ((support t).card:ℝ) ≤ Real.exp t := by
  refine le_trans (b:=(cap t:ℝ)) ?_ (Nat.floor_le (Real.exp_pos _).le)
  norm_cast
  exact (card_filter_le _ _).trans (by simp)
end
end TwinDual

namespace TwinDual
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {g r d a b x n : ℕ} {t u : ℝ}
open TwinCenter (unit unit_pow unit_top pow_step beat_power log_3x)

def edge (x : ℕ) := Real.log x / 2 - unit x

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
end
end TwinDual
end

section
namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}
open TwinMain (u u_mul u_prime_pow beta)
open TwinTwist (sf_induction)

lemma two_sf (hr : valid r) : Squarefree (2*r) :=
  (Nat.squarefree_mul (Nat.coprime_two_left.mpr hr.1)).mpr ⟨Nat.prime_two.squarefree,hr.2⟩

lemma local_factor {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
    u p = (μ p:ℝ) / p.totient := by
  have h2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) ho
  have he : u p = beta p := by simpa only [Nat.zero_add,pow_one] using u_prime_pow hp 0
  rw [he,beta,if_neg h2,moebius_apply_prime hp,Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  norm_num

lemma valid_factor (hr : valid r) : u r = (μ r:ℝ) / r.totient := by
  refine sf_induction (P:=fun d => Odd d → u d = (μ d:ℝ) / d.totient) ?_ ?_ hr.2 hr.1
  · simp [u_mul.map_one]
  intro p r hp hc _ ih h
  obtain ⟨ho,hu⟩ := Nat.odd_mul.mp h
  rw [u_mul.map_mul_of_coprime hc,local_factor hp ho,ih hu,
    isMultiplicative_moebius.map_mul_of_coprime hc,Nat.totient_mul hc,
    Int.cast_mul,Nat.cast_mul]
  ring

lemma remove_powers (hg : 0 < g) (hh : h ∈ components g N) : u (g*h) = u g := by
  obtain ⟨hh,hs⟩ := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp (mem_filter.mp hh).2
  rw [u,coe_mul_zeta_apply,coe_mul_zeta_apply]
  symm
  apply sum_subset
  · exact fun d hd => Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hd).1.trans (dvd_mul_right _ _),mul_ne_zero hg.ne' hh⟩
  intro d hd hng
  have hns : ¬Squarefree d := by
    intro hsf
    refine hng (Nat.mem_divisors.mpr ⟨(TwinCenter.sf_dvd hsf hg.ne').mpr ?_,hg.ne'⟩)
    have hu := Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (mul_ne_zero hg.ne' hh)
    rwa [Nat.primeFactors_mul hg.ne' hh,union_eq_left.mpr hs] at hu
  simp [TwinMain.a_apply,moebius_eq_zero_of_not_squarefree hns]

lemma atom (hr : valid r) (hh : h ∈ components (2*r) N) :
    |c (2*r*h)| = 1 / (r.totient * (2*(r:ℝ)*h)) := by
  have h0 := hr.pos
  have hμ : |(μ r:ℝ)| = 1 := by
    have h : (μ r:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hr.2
    rw [← Real.sqrt_sq_eq_abs,h,Real.sqrt_one]
  have hu : u 2 = 1 := by simpa [beta] using u_prime_pow Nat.prime_two 0
  rw [c,remove_powers (by omega) hh,u_mul.map_mul_of_coprime (Nat.coprime_two_left.mpr hr.1),
    hu,one_mul,valid_factor hr,abs_div,abs_div,hμ,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  push_cast
  ring
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}

lemma log_root (hk : 0 < k) : (1+Real.log k)^8 ≤ (17:ℝ)^8 * Real.sqrt k := by
  have h0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 := Real.one_le_rpow h0 (by norm_num : (0:ℝ) ≤ 1/16)
  have h2 := Real.log_le_rpow_div (Nat.cast_nonneg k) (by norm_num : (0:ℝ) < 1/16)
  have h3 : 1+Real.log k ≤ 17*(k:ℝ)^((1:ℝ)/16) := by linarith
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg k)) h3 8).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
  norm_num

def Fast (B : ℝ) :=
  ∀ (N k : ℕ), 1 ≤ k → k ≤ N → (gSum (N/k))^2 * Real.log N ^ 8 ≤ B * Real.sqrt k

lemma kernel_rate : ∃ B : ℝ, 0 < B ∧ Fast B := by
  obtain ⟨C,hc,h⟩ := gSum_rate
  refine ⟨(16*C)^2 + 4*2^8*17^8, by positivity,?_⟩
  intro N k hk hh
  have h0 := Real.log_natCast_nonneg N
  have hz := Real.log_natCast_nonneg k
  have hu : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  rcases le_or_gt (Real.log N) (2*Real.log (N/k:ℕ)) with hl|hl
  · have h1 : |gSum (N/k)| * Real.log N ^ 4 ≤ 16*C := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hl 4) (abs_nonneg _)).trans ?_
      rw [mul_pow]
      linarith only [h (N/k)]
    rw [show gSum (N/k)^2 * Real.log N ^ 8 =
        (|gSum (N/k)| *Real.log N ^ 4)^2 by rw [mul_pow,sq_abs,← pow_mul]]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans
      ((le_add_of_nonneg_right (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hu))
  have hm := (abs_le.mp (TwinMain.rem_bound hk hh)).2
  unfold TwinMain.remLog at hm
  have hb : Real.log N ≤ 2*(1+Real.log k) := by linarith
  have hw : gSum (N/k)^2 ≤ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_gSum_le_two _) 2).trans_eq (by norm_num)
  refine (mul_le_mul hw (pow_le_pow_left₀ h0 hb 8) (by positivity) (by positivity)).trans ?_
  rw [mul_pow]
  linarith only [log_root hk,mul_nonneg (sq_nonneg (16*C)) (Real.sqrt_nonneg (k:ℝ))]
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}
open TwinDual (twice_valid twice_invalid linear_divisors pair_divisors phi_corr)
open TwinSelberg (corr corr_summable)

abbrev idx (N : ℕ) := support (Real.log N)

lemma full (hN : 0 < N) : cap (Real.log N) = N := by
  rw [cap,Real.exp_log (by positivity),Nat.floor_natCast]

lemma mem_idx (hN : 0 < N) : r ∈ idx N ↔ valid r ∧ r ≤ N := by
  rw [idx,mem_support,full hN]

def R (N r : ℕ) : ℝ := ∑ d ∈ idx N, pick r d ((μ d:ℝ) / d)

lemma row_sum (hN : 0 < N) (r : ℕ) :
    R N r = ∑ d ∈ Icc 1 N with r ∣ d, -(μ (2*d):ℝ)/d := by
  rw [R,idx,support,full hN,sum_filter,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : valid d
  · by_cases hr : r ∣ d <;> simp [pick,h,hr,twice_valid h]
  simp [h,twice_invalid h]

theorem row_formula (hN : 0 < N) (hr : 0 < r) :
    R N r = -harmonicRow (2*r) (N/r)/r := by
  rw [row_sum hN,harmonicRow,← sum_neg_distrib,sum_div]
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
  rw [mul_assoc 2 r,Nat.mul_div_cancel' hd,← hm]
  ring

theorem row_square (hN : 0 < N) (hr : valid r) :
    R N r ^ 2 ≤ 2/(r.totient * (r:ℝ)) *
        ∑ h ∈ components (2*r) (N/r), (gSum (N/(r*h)))^2 / h := by
  have h0 := hr.pos
  have h1 := phi_pos h0
  have hi : 0 < 2*r := by omega
  have hμ : (μ (2*r):ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (two_sf hr)
  rw [row_formula hN h0,harmonic_expand hi,div_pow,neg_sq,mul_pow,hμ,one_mul]
  have w := weighted_square (components (2*r) (N/r)) (fun h => gSum (N/r/h))
    (fun h => 1/(h:ℝ)) (fun i => by positivity)
  simp_rw [mul_one_div,Nat.div_div_eq_div_mul] at w ⊢
  have l := component_mass (2*r) (N/r)
  rw [weight_phi hi,Nat.totient_mul (Nat.coprime_two_left.mpr hr.1),Nat.totient_two,one_mul] at l
  refine (div_le_div_of_nonneg_right (w.trans (mul_le_mul_of_nonneg_right l
    (sum_nonneg fun i _ => by positivity))) (sq_nonneg _)).trans_eq ?_
  push_cast
  field_simp
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}

lemma item_le {B : ℝ} (hB : 0 < B) (hb : Fast B) (hr : valid r)
    (hh : h ∈ components (2*r) (N/r)) :
    2/(r.totient * (r:ℝ)) * ((gSum (N/(r*h)))^2/h) * Real.log N ^ 8 ≤
      4*B * major (2*r*h) := by
  have h0 := hr.pos
  have h1 := phi_pos h0
  obtain ⟨h2,h3⟩ := mem_Icc.mp (mem_filter.mp hh).1
  have h4 := hb N (r*h) (Nat.mul_pos h0 h2) (by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le h0).mp h3)
  have h5 : Real.sqrt ((r*h:ℕ):ℝ) ≤ Real.sqrt ((2*r*h:ℕ):ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_right h (show r ≤ 2*r by omega))
  rw [major,atom hr hh]
  refine le_trans (b:=2/(r.totient * (r:ℝ)) *
    (((gSum (N/(r*h)))^2 * Real.log N ^ 8)/h)) (by exact le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (h4.trans (mul_le_mul_of_nonneg_left h5 hB.le)) (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem row_rate {B : ℝ} (hB : 0 < B) (hb : Fast B) (hN : 0 < N) (hr : valid r) :
    R N r ^ 2 * Real.log N ^ 8 ≤
      4*B * ∑ h ∈ components (2*r) (N/r), major (2*r*h) := by
  refine (mul_le_mul_of_nonneg_right (row_square hN hr) (by positivity)).trans ?_
  rw [mul_sum,sum_mul,mul_sum]
  exact sum_le_sum fun h hh => item_le hB hb hr hh

theorem component_total (N : ℕ) :
    ∑ r ∈ idx N, ∑ h ∈ components (2*r) (N/r), major (2*r*h) ≤ ∑' n : ℕ, major n := by
  rw [sum_sigma' _ (fun r => components (2*r) (N/r)) (fun r h => major (2*r*h))]
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => 2*z.1*z.2
  have hi : Set.InjOn f ↑((idx N).sigma fun r => components (2*r) (N/r)) := by
    rintro ⟨r,h⟩ hx ⟨s,k⟩ hy he
    obtain ⟨hr,hh⟩ := mem_sigma.mp hx
    obtain ⟨hs,hk⟩ := mem_sigma.mp hy
    change 2*r*h=2*s*k at he
    have h1 := TwinCenter.recover (two_sf (mem_support.mp hr).1) hh
    have h2 := TwinCenter.recover (two_sf (mem_support.mp hs).1) hk
    change (∏ p ∈ (2*r*h).primeFactors,p) = 2*r at h1
    rw [he] at h1
    have heq : r = s := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h1.symm.trans h2)
    subst s
    have hp : 0 < r := (mem_support.mp hr).1.pos
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) he
    subst k
    rfl
  have h := major_summable.sum_le_tsum (((idx N).sigma fun r =>
    components (2*r) (N/r)).image f) (fun n _ => major_nn n)
  rw [sum_image hi] at h
  exact h

def energy (N : ℕ) : ℝ := ∑ r ∈ idx N, R N r ^ 2

theorem energy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → energy N * Real.log N ^ 8 ≤ C := by
  obtain ⟨B,hB,hb⟩ := kernel_rate
  refine ⟨4*B * |∑' n : ℕ, major n| + 1, by positivity,?_⟩
  intro N hN
  rw [energy,sum_mul]
  refine (sum_le_sum fun r hr => row_rate hB hb hN (mem_support.mp hr).1).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((component_total N).trans (le_abs_self _))
    (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}
open TwinDual (twice_valid twice_invalid linear_divisors pair_divisors phi_corr)
open TwinSelberg (corr corr_summable)

def single (N : ℕ) := ∑ d ∈ idx N, (μ d:ℝ)/d.totient

def pair (N : ℕ) :=
  ∑ a ∈ idx N, ∑ b ∈ idx N, if a.Coprime b then
    ((μ a:ℝ)/a)*((μ b:ℝ)/b) else 0

theorem single_rows (N : ℕ) :
    single N = ∑ r ∈ idx N, R N r / r.totient := by
  simp_rw [R,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => (linear_divisors hd _).symm

theorem pair_rows (N : ℕ) :
    pair N = ∑ r ∈ idx N, R N r * ((μ r:ℝ) * R N r) := by
  symm
  simp_rw [R,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← pair_divisors ha]
  exact sum_congr rfl fun r _ => by ring

lemma mu_abs (d : ℕ) : |(μ d:ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem pair_le (N : ℕ) : |pair N| ≤ energy N := by
  rw [pair_rows]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [mul_left_comm,abs_mul,← sq,abs_of_nonneg (sq_nonneg (R N r))]
  exact mul_le_of_le_one_left (sq_nonneg _) (mu_abs r)

theorem single_le (N : ℕ) :
    single N ^ 2 ≤ energy N * (∑' r : ℕ, |corr r|) := by
  have h := sum_mul_sq_le_sq_mul_sq (idx N) (R N) (fun r => 1/(r.totient:ℝ))
  simp_rw [mul_one_div,div_pow,one_pow] at h
  rw [single_rows]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact (sum_le_sum fun r hr => phi_corr (mem_support.mp hr).1).trans
    (corr_summable.sum_le_tsum _ (fun _ _ => abs_nonneg _))

theorem main_bounds :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N →
      |pair N| * Real.log N ^ 8 ≤ A ∧ |single N| * Real.log N ^ 4 ≤ A := by
  obtain ⟨C,hC,h⟩ := energy_bound
  let T := ∑' r : ℕ, |corr r|
  have ht : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨C+Real.sqrt (C*T),by positivity,fun N hN => ⟨?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (pair_le N) (by positivity)).trans
      ((h N hN).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  refine le_trans ?_ (le_add_of_nonneg_left hC.le)
  have hs := mul_le_mul_of_nonneg_right (single_le N) (by positivity : 0 ≤ Real.log N ^ 8)
  have hh : (|single N| * Real.log N ^ 4)^2 ≤ C*T := by
    rw [mul_pow,sq_abs,← pow_mul]
    rw [mul_right_comm] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (h N hN) ht)
  exact Real.le_sqrt_of_sq_le hh
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}

def allPairs (x N : ℕ) : ℝ :=
  ∑ n ∈ odds x, partialMu n N * partialMu (n+2) N

lemma partial_sum (hN : 0 < N) (hn : Odd n) :
    partialMu n N = ∑ d ∈ idx N, if d ∣ n then (μ d:ℝ) else 0 := by
  have he : partialMu n N =
      ∑ d ∈ (n.divisors.filter (· ≤ N)) with d ∈ idx N, (μ d:ℝ) := by
    symm
    refine sum_filter_of_ne fun d hd h => ?_
    obtain ⟨hd,hle⟩ := mem_filter.mp hd
    have hsf : Squarefree d := by
      by_contra hh
      simp [moebius_eq_zero_of_not_squarefree hh] at h
    exact (mem_idx hN).mpr ⟨⟨hn.of_dvd_nat (Nat.mem_divisors.mp hd).1,hsf⟩,hle⟩
  have hd : (n.divisors.filter (· ≤ N)).filter (· ∈ idx N) = (idx N).filter (· ∣ n) := by
    ext d
    simp only [mem_filter,mem_idx hN,Nat.mem_divisors]
    have h0 : n ≠ 0 := hn.pos.ne'
    tauto
  rw [he,hd,sum_filter]

theorem both_sum (hN : 0 < N) (x : ℕ) :
    allPairs x N = ∑ a ∈ idx N, ∑ b ∈ idx N,
      ((lattice x a b).card:ℝ) * ((μ a:ℝ) * (μ b:ℝ)) := by
  have h (n : ℕ) (hn : n ∈ odds x) : partialMu n N * partialMu (n+2) N =
      ∑ a ∈ idx N, ∑ b ∈ idx N, if a ∣ n ∧ b ∣ n+2 then
        (μ a:ℝ) * (μ b:ℝ) else 0 := by
    have ho := (mem_filter.mp hn).2
    rw [partial_sum hN ho,partial_sum hN (TwinDual.shift_odd ho),sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n+2 <;> simp [ha,hb]
  rw [allPairs,sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,lattice]
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}

lemma pair_error (ha : a ∈ idx N) (hb : b ∈ idx N) (x : ℕ) :
    |((lattice x a b).card:ℝ)*((μ a:ℝ) * (μ b:ℝ)) -
        x/2*(if a.Coprime b then ((μ a:ℝ)/a)*((μ b:ℝ)/b) else (0:ℝ))| ≤ 1 := by
  have h := lattice_error (mem_support.mp ha).1.1 (mem_support.mp hb).1.1 x
  have he : x/2*(if a.Coprime b then ((μ a:ℝ)/a)*((μ b:ℝ)/b) else (0:ℝ)) =
      (if a.Coprime b then (x:ℝ)/(2*(a*b:ℕ)) else 0)*((μ a:ℝ) * (μ b:ℝ)) := by
    split <;> push_cast <;> ring
  rw [he,← sub_mul,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) h).trans ?_
  exact mul_le_one₀ (mu_abs a) (abs_nonneg _) (mu_abs b)

theorem both_bound (hN : 0 < N) (x : ℕ) :
    |allPairs x N - (x:ℝ)/2*pair N| ≤ (N:ℝ)^2 := by
  rw [both_sum hN,pair,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (a : ℕ) (ha : a ∈ idx N) :
      |(∑ b ∈ idx N, ((lattice x a b).card:ℝ)*((μ a:ℝ) * (μ b:ℝ))) -
        x/2*(∑ b ∈ idx N, if a.Coprime b then
          ((μ a:ℝ)/a)*((μ b:ℝ)/b) else (0:ℝ))| ≤
        ((idx N).card:ℝ)*1 := by
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=idx N) (fun b hb => pair_error ha hb x)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have hs := TwinDual.support_size (Real.log N)
  rw [Real.exp_log (by positivity)] at hs
  rw [mul_one,sq]
  exact mul_self_le_mul_self (by positivity) hs
end
end TwinDelta
end

section
namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}
open TwinCenter (unit unit_top)
open TwinDual (edge edge_ratio shift_odd spare)
variable {y q : ℕ}

/-- A uniform interval of truncation parameters. -/

structure Level (x N : ℕ) : Prop where
  pos : 0 < N
  le : N ≤ x
  lo : Real.log x ≤ 5*Real.log N
  hi : Real.log N ≤ edge x

lemma short :
    ∀ᶠ x : ℕ in atTop, ∀ N, Level x N → (N:ℝ)^2 * Real.log x ^ 8 ≤ x := by
  filter_upwards [spare 8,unit_top.eventually_ge_atTop 0] with x h hu
  intro N hn
  have hg := h x le_rfl (by omega)
  rw [Real.rpow_ofNat] at hg
  have h0 := hn.pos
  have hx := h0.trans_le hn.le
  refine (mul_le_mul_of_nonneg_left hg (sq_nonneg (N:ℝ))).trans ?_
  have hh := hn.hi
  calc
    _ = Real.exp (Real.log N + Real.log N + unit x) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),sq]
    _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by unfold edge at hh;linarith)
    _ = _ := Real.exp_log (by positivity)

lemma raise_log {c : ℝ} (h : Level x N) (k : ℕ) (a : ℝ)
    (ha : |a| * Real.log N ^ k ≤ c) :
    |a| * Real.log x ^ k ≤ 5^k * c := by
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) h.lo k) (abs_nonneg a)).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem all_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ N, Level x N →
      |allPairs x N| * Real.log x ^ 8 ≤ C*x := by
  obtain ⟨A,hA,h⟩ := main_bounds
  refine ⟨1+5^8*A,by positivity,?_⟩
  filter_upwards [short] with x hx
  intro N hn
  have h1 := mul_le_mul_of_nonneg_right (both_bound hn.pos x)
    (by positivity : 0 ≤ Real.log x ^ 8)
  have h2 := mul_le_mul_of_nonneg_left (raise_log hn 8 _ (h N hn.pos).1)
    (by positivity : (0:ℝ) ≤ x/2)
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (allPairs x N)
    ((x:ℝ)/2*pair N))) (by positivity)).trans ?_
  rw [add_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ x/2)]
  linarith only [h1.trans (hx N hn),h2,mul_nonneg hA.le (Nat.cast_nonneg (α:=ℝ) x)]
end
end TwinDelta
end

section
namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}
open TwinCenter (unit unit_top)
open TwinDual (edge edge_ratio shift_odd spare)
variable {y q : ℕ}
open OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2 (H1 H2 H3)

lemma two_fifths :
    ∀ᶠ N : ℕ in atTop, Level (N^5) (N^2) := by
  have he := edge_ratio.eventually_const_lt (by norm_num : (2:ℝ)/5 < 1/2)
  filter_upwards [(tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)).eventually he,
    eventually_ge_atTop 2] with N h hn
  have h0 : 0 < Real.log ((N^5:ℕ):ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < N^5 from one_lt_pow₀ (by omega) (by decide)))
  have hi := (lt_div_iff₀ h0).mp h
  have heq (k : ℕ) : Real.log (N^k:ℕ) = k * Real.log N := by
    rw [Nat.cast_pow,Real.log_pow]
  rw [heq] at hi
  push_cast at hi
  refine ⟨by positivity,Nat.pow_le_pow_right (by omega) (by decide),?_,?_⟩
  · rw [heq,heq]
    push_cast
    linarith [Real.log_natCast_nonneg N]
  rw [heq]
  push_cast
  linarith

lemma short_value (hN : 0 < N) :
    (∑ d ∈ Icc 1 N with Odd d ∧ Squarefree d, (μ d:ℝ)/d.totient) = single N := by
  rw [single,idx,support,full hN]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp [valid]
end
end TwinDelta

namespace TwinDelta
open Filter Finset ArithmeticFunction
open TwinSelberg (valid cap support mem_support pick)
open TwinBilinear (log_nat)
open TwinUpper (weightW)
open TwinCenter (components component_mass inverseNat weight_phi phi_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinDual (odds lattice lattice_error)
open TwinCenter (partialMu harmonicRow harmonic_expand weighted_square)
open HLTypeIbTail (gSum gSum_rate abs_gSum_le_two)
open TwinMain (c major major_nn major_summable)
variable {g r d a b x n N k h : ℕ} {t : ℝ}
open TwinCenter (unit unit_top)
open TwinDual (edge edge_ratio shift_odd spare)
variable {y q : ℕ}
open OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2 (H1 H2 H3)

theorem arithmetic : H2 := by
  obtain ⟨A,hA,h⟩ := all_rate
  obtain ⟨B,hB,g⟩ := main_bounds
  refine ⟨A+5^4*B,by positivity,?_⟩
  filter_upwards [two_fifths,(tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)).eventually h]
    with N hn ha
  dsimp only
  rw [short_value hn.pos]
  constructor
  · simp only [Int.cast_sum,Int.cast_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 5^4*B by positivity)) (by positivity))
    simpa only [allPairs,odds,partialMu,Int.cast_sum] using ha _ hn
  exact (raise_log hn 4 _ (g _ hn.pos).2).trans (le_add_of_nonneg_left hA.le)
end
end TwinDelta
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2.H2 := TwinDelta.arithmetic
