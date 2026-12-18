import OMAReductions.R_Erdos660_erdos_660_R2

open Filter
open scoped EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos660_erdos_660_R2.H1 := by
  intro hcore ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have h1 := (div_lt_iff₀ hε).mp hk
  filter_upwards [hcore k] with n hn P hP hpoly
  have hnat : (k : ℝ) * (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * (distinctDistances P : ℝ) := by
    exact_mod_cast hn P hP hpoly
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by nlinarith : 0 ≤ ε * ((k : ℝ) + 1) - 1)]
