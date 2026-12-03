import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1
import Mathlib

/-!
# Erdos1087.erdos_1087.R2.H2.R1.H1: the bridge

Given ε > 0 choose m with 1 / m ≤ ε. For a point set with n ≥ 3 points the integer bound
t ^ m ≤ C n ^ (2 m + 1) gives t = (t ^ m) ^ (1 / m) ≤ C ^ (1 / m) n ^ (2 + 1 / m) ≤
C ^ (1 / m) n ^ (2 + ε). With fewer than 3 points there are no triples, so t = 0.
-/

namespace BridgePow

theorem core (m n t C a : ℕ) (ε : ℝ) (hm : 0 < m) (hε : 1 / (m : ℝ) ≤ ε) (hn : 1 ≤ n)
    (h : t ^ m ≤ C * n ^ (a * m + 1)) :
    (t : ℝ) ≤ (C : ℝ) ^ ((m : ℝ))⁻¹ * (n : ℝ) ^ ((a : ℝ) + ε) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hreal : (t : ℝ) ^ m ≤ (C : ℝ) * (n : ℝ) ^ (a * m + 1) := by exact_mod_cast h
  have s1 : (t : ℝ) = ((t : ℝ) ^ m) ^ ((m : ℝ))⁻¹ :=
    (Real.pow_rpow_inv_natCast ht0 hm.ne').symm
  have s2 : ((t : ℝ) ^ m) ^ ((m : ℝ))⁻¹ ≤ ((C : ℝ) * (n : ℝ) ^ (a * m + 1)) ^ ((m : ℝ))⁻¹ :=
    Real.rpow_le_rpow (by positivity) hreal (by positivity)
  have s3 : ((C : ℝ) * (n : ℝ) ^ (a * m + 1)) ^ ((m : ℝ))⁻¹ =
      (C : ℝ) ^ ((m : ℝ))⁻¹ * (n : ℝ) ^ ((a : ℝ) + 1 / (m : ℝ)) := by
    rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    congr 2
    push_cast
    field_simp
  have s4 : (n : ℝ) ^ ((a : ℝ) + 1 / (m : ℝ)) ≤ (n : ℝ) ^ ((a : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  calc (t : ℝ) = ((t : ℝ) ^ m) ^ ((m : ℝ))⁻¹ := s1
    _ ≤ ((C : ℝ) * (n : ℝ) ^ (a * m + 1)) ^ ((m : ℝ))⁻¹ := s2
    _ = (C : ℝ) ^ ((m : ℝ))⁻¹ * (n : ℝ) ^ ((a : ℝ) + 1 / (m : ℝ)) := s3
    _ ≤ (C : ℝ) ^ ((m : ℝ))⁻¹ * (n : ℝ) ^ ((a : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left s4 (by positivity)

theorem pick (lb : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, lb ≤ j ∧ 0 < j ∧ 1 / (j : ℝ) ≤ ε := by
  obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
  have hj0R : (0 : ℝ) < (j0 : ℝ) := lt_trans (by positivity) hj0
  have hj0pos : 0 < j0 := by exact_mod_cast hj0R
  refine ⟨j0 + lb, by omega, by omega, ?_⟩
  have hR : (0 : ℝ) < ((j0 + lb : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j0 + lb)
  rw [div_le_iff₀ hR]
  have h1 := (div_lt_iff₀ hε).mp hj0
  have h2 : (j0 : ℝ) ≤ ((j0 + lb : ℕ) : ℝ) := by exact_mod_cast (by omega : j0 ≤ j0 + lb)
  nlinarith

end BridgePow

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm1, hm0, hmε⟩ := BridgePow.pick 1 ε hε
  obtain ⟨C, hC, hP⟩ := h m hm1
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hc : (0 : ℝ) < (C : ℝ) ^ ((m : ℝ))⁻¹ := Real.rpow_pos_of_pos hCR _
  refine ⟨(C : ℝ) ^ ((m : ℝ))⁻¹, hc, fun P => ?_⟩
  rcases Nat.lt_or_ge P.card 3 with hlt | hge
  · have hempty : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr hlt
    rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hcore := BridgePow.core m P.card _ C 2 ε hm0 hmε (by omega) (hP P hge)
    have e : ((2 : ℕ) : ℝ) + ε = 2 + ε := by norm_num
    rw [e] at hcore
    exact hcore
