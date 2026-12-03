import OMAReductions.R_oeis_a347865_R1
import Mathlib

/-!
# oeis-a347865.R1.H1: primes p ≡ 1, 3 (mod 8) are of the form w ^ 2 + 2 x ^ 2

Since -2 is a square modulo p, say s ^ 2 = -2, Thue's pigeonhole argument applies: with
k = ⌊√p⌋ there are (k + 1) ^ 2 > p pairs (a, b) with 0 ≤ a, b ≤ k, so two of them have the same
value of a - s b modulo p. Their difference (u, v) ≠ (0, 0) satisfies u ≡ s v, hence p divides
u ^ 2 + 2 v ^ 2, and 0 < u ^ 2 + 2 v ^ 2 ≤ 3 k ^ 2 < 3 p. So u ^ 2 + 2 v ^ 2 is p or 2 p; in the
second case u = 2 t is even and v ^ 2 + 2 t ^ 2 = p.
-/

namespace A347865H1

theorem sol : OMA.R_oeis_a347865_R1.H1 := by
  intro p hp h8
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.sqrt p := ⟨_, rfl⟩
  have hk1 : p < (k + 1) * (k + 1) := by rw [hk]; exact Nat.lt_succ_sqrt p
  have hk2 : k * k ≤ p := by rw [hk]; exact Nat.sqrt_le p
  have hk3 : k * k < p := by
    refine lt_of_le_of_ne hk2 ?_
    intro e
    rcases hp.eq_one_or_self_of_dvd k ⟨k, e.symm⟩ with h1 | h1
    · rw [h1] at e
      exact hp.one_lt.ne' e.symm
    · rw [h1] at e
      have := hp.two_le
      nlinarith
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p :=
    fun x => ((x.1 : ℕ) : ZMod p) - s * ((x.2 : ℕ) : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hk1
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  obtain ⟨a1, ha1⟩ : ∃ a : ℕ, a = (x.1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ a : ℕ, a = (x.2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a : ℕ, a = (y.1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ a : ℕ, a = (y.2 : ℕ) := ⟨_, rfl⟩
  have la1 : a1 ≤ k := by rw [ha1]; exact Nat.lt_succ_iff.mp x.1.isLt
  have lb1 : b1 ≤ k := by rw [hb1]; exact Nat.lt_succ_iff.mp x.2.isLt
  have la2 : a2 ≤ k := by rw [ha2]; exact Nat.lt_succ_iff.mp y.1.isLt
  have lb2 : b2 ≤ k := by rw [hb2]; exact Nat.lt_succ_iff.mp y.2.isLt
  have hf' : (a1 : ZMod p) - s * (b1 : ZMod p) = (a2 : ZMod p) - s * (b2 : ZMod p) := by
    rw [ha1, hb1, ha2, hb2]
    exact hf
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (a1 : ℤ) - (a2 : ℤ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = (b1 : ℤ) - (b2 : ℤ) := ⟨_, rfl⟩
  have huv : (u : ZMod p) = s * (v : ZMod p) := by
    rw [hu, hv]
    push_cast
    linear_combination hf'
  have hdvd : (p : ℤ) ∣ u ^ 2 + 2 * v ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [huv]
    linear_combination ((v : ZMod p) ^ 2) * hs.symm
  have hu2 : u ^ 2 ≤ (k : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have hv2 : v ^ 2 ≤ (k : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have hkp : (k : ℤ) ^ 2 < p := by
    rw [sq]
    exact_mod_cast hk3
  have hpos : 0 < u ^ 2 + 2 * v ^ 2 := by
    by_contra hneg
    have h1 := sq_nonneg u
    have h2 := sq_nonneg v
    have hu0 : u = 0 := by
      have h0 : u ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    have hv0 : v = 0 := by
      have h0 : v ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    apply hxy
    apply Prod.ext
    · apply Fin.ext
      rw [← ha1, ← ha2]
      omega
    · apply Fin.ext
      rw [← hb1, ← hb2]
      omega
  have hlt : u ^ 2 + 2 * v ^ 2 < 3 * p := by linarith
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : 0 < c := by
    by_contra h
    have h3 : c ≤ 0 := not_lt.mp h
    have := mul_nonpos_of_nonneg_of_nonpos hp0.le h3
    linarith
  have hc3 : c < 3 := by
    by_contra h
    have h3 : 3 ≤ c := not_lt.mp h
    have := mul_le_mul_of_nonneg_left h3 hp0.le
    linarith
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · refine ⟨u.natAbs, v.natAbs, ?_⟩
    have h : ((u.natAbs : ℕ) : ℤ) ^ 2 + 2 * ((v.natAbs : ℕ) : ℤ) ^ 2 = p := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
      linarith
    exact_mod_cast h
  · rcases Int.even_or_odd' u with ⟨t, ht | ht⟩
    · refine ⟨v.natAbs, t.natAbs, ?_⟩
      have h : ((v.natAbs : ℕ) : ℤ) ^ 2 + 2 * ((t.natAbs : ℕ) : ℤ) ^ 2 = p := by
        rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
        rw [ht] at hc
        nlinarith
      exact_mod_cast h
    · exfalso
      rw [ht] at hc
      have h4 : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
      rw [h4] at hc
      omega

end A347865H1

theorem OMA.solution : OMA.R_oeis_a347865_R1.H1 := A347865H1.sol
