import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1
import Mathlib

/-!
# Erdos208.erdos_208.variants.log_bound.R1.H2.R1.H1: the bridge

Take c = 1 / m. Then c log x = log x / m, so the two statements coincide for x ≥ X.
-/

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1.H1 := by
  rintro ⟨m, X, hm, hX⟩
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop X] with x hx
  have h1 := hX x hx
  have e : 1 / (m : ℝ) * Real.log (x : ℝ) = Real.log (x : ℝ) / (m : ℝ) := by ring
  rw [e]
  exact h1
