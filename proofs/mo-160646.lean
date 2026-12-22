import OMAStatements.S_mo_160646

open OMA.S_mo_160646

private lemma quadratic_value (z : ℂ) (hz : 13 * z ^ 2 - 2 * z + 1 = 0) :
    liNegThree z = -13 / 24 := by
  have hn : 1 - z ≠ 0 := by
    intro h
    have he : z = 1 := by linear_combination -h
    norm_num [he] at hz
  unfold liNegThree
  field_simp
  linear_combination (z ^ 2 - 2 * z + 13) * hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160646.main) := by
  rintro ⟨g, hg⟩
  let s := Real.sqrt 12
  have hs : s ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hp : 0 < s := Real.sqrt_pos.2 (by norm_num)
  let z (t : ℝ) : ℂ := ⟨1 / 13, t / 13⟩
  have hq (t : ℝ) (ht : t ^ 2 = 12) : 13 * z t ^ 2 - 2 * z t + 1 = 0 := by
    apply Complex.ext <;>
      norm_num [z, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im] <;> nlinarith
  have hn (t : ℝ) (ht : t ^ 2 = 12) : ‖z t‖ < 1 := by
    have h := Complex.sq_norm (z t)
    change ‖z t‖ ^ 2 = (1 / 13 : ℝ) * (1 / 13) + (t / 13) * (t / 13) at h
    nlinarith [norm_nonneg (z t)]
  have hm : (-s) ^ 2 = 12 := by simpa using hs
  have h1 := hg (z s) (hn s hs)
  have h2 := hg (z (-s)) (hn _ hm)
  rw [quadratic_value _ (hq s hs)] at h1
  rw [quadratic_value _ (hq _ hm)] at h2
  have he := congrArg Complex.im (h1.symm.trans h2)
  change s / 13 = -s / 13 at he
  linarith
