import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1
import Mathlib

/-!
# OeisA245211.conjecture.R3.H2.R1.H2: the bridge

This is exactly the theorem cut_gcd proved in the merged parent reduction OeisA245211.conjecture.R3 (credit to its author); the step restates it.
-/

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R3_H2_R1.H2 := by
  intro x y hx hy hc hf
  exact OMA.R_OeisA245211_conjecture_R3.cut_gcd hx hy hc hf
