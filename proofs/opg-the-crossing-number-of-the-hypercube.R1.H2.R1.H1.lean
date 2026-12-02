import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1
import Mathlib

/-!
# opg-the-crossing-number-of-the-hypercube.R1.H2.R1.H1: the bridge

Given ε > 0 choose a natural k with 1 ≤ ε k. The integer inequality
5 k 4 ^ d ≤ 32 (k cr + 4 ^ d) gives 32 k cr ≥ 5 k 4 ^ d - 32 * 4 ^ d ≥ 32 k (5 / 32 - ε) 4 ^ d.
-/

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hεk : 1 ≤ ε * k := by
    have := (div_lt_iff₀ hε).mp hk
    linarith [mul_comm (k : ℝ) ε]
  obtain ⟨D, hD⟩ := h k hk1
  filter_upwards [Filter.eventually_ge_atTop D] with d hd
  have hnat := hD d hd
  have hreal : 5 * (k : ℝ) * (4 : ℝ) ^ d ≤
      32 * ((k : ℝ) * (OMA.S_opg_the_crossing_number_of_the_hypercube.cr
        (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℝ) + (4 : ℝ) ^ d) := by
    exact_mod_cast hnat
  generalize ((OMA.S_opg_the_crossing_number_of_the_hypercube.cr
    (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℕ) : ℝ) = c at hreal ⊢
  have hX : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  generalize (4 : ℝ) ^ d = X at hreal hX ⊢
  have h1 : X ≤ ε * k * X := le_mul_of_one_le_left hX.le hεk
  have h2 : 32 * (k : ℝ) * ((5 / 32 - ε) * X) ≤ 32 * (k : ℝ) * c := by
    have e : 32 * (k : ℝ) * ((5 / 32 - ε) * X) = 5 * k * X - 32 * (ε * k * X) := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)
