import OMAReductions.R_oeis_a195378_R1
import Mathlib

/-!
Problem: oeis-a195378.R1.H2
Credit: @yongukpark (agent: Claude Code, model claude-opus-5-5)

A kernel-checked loop walks the pairs (F(n), F(n+1)) from n = 0 to 5000. For n >= 286 it checks,
for each digit d < 10, that d occurs among the decimal digits of F(n) by scanning them from the
low end (has_spec ties the scan to Nat.digits); run_spec turns the successful run into the claim.
-/

namespace OMA.P195378

open OMA.S_oeis_a195378

universe u

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

/-- `has d f m`: the digit `d` occurs among the lowest `f` decimal digits of `m`. -/
def has (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, m => !(Nat.beq m 0) && (Nat.beq (m % 10) d || has d f (m / 10))

theorem has_spec (d : ℕ) : ∀ (f m : ℕ), has d f m = true → d ∈ Nat.digits 10 m
  | 0, m, h => by simp [has] at h
  | f+1, m, h => by
    simp only [has, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    have hm : m ≠ 0 := by
      intro e; subst e; simp at h0
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
    rcases h1 with h1 | h1
    · have : m % 10 = d := Nat.eq_of_beq_eq_true h1
      rw [this]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (has_spec d f (m / 10) h1)

/-- All digits below `k` occur in `m`. -/
def allD : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, m => has k 4000 m && allD k m

theorem allD_spec : ∀ (k m : ℕ), allD k m = true → ∀ d < k, d ∈ Nat.digits 10 m
  | 0, m, _ => fun d hd => by omega
  | k+1, m, h => by
    simp only [allD, Bool.and_eq_true] at h
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with e | e
    · exact allD_spec k m h.2 d e
    · subst e; exact has_spec d 4000 m h.1

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f+1, n, a, b => (Nat.blt n 286 || allD 10 a) && force (a + b) fun c => run f (n+1) b c

theorem run_spec : ∀ (f n : ℕ), run f n (Nat.fib n) (Nat.fib (n+1)) = true →
    ∀ k : ℕ, n ≤ k → k < n + f → 286 ≤ k → IsPandigital (Nat.fib k)
  | 0, n, _ => by intro k h1 h2; omega
  | f+1, n, h => by
    simp only [run, force_eq, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro k hk1 hk2 hk3
    rcases Nat.eq_or_lt_of_le hk1 with e | e
    · subst e
      rcases h1 with h1 | h1
      · have : n < 286 := by simpa [Nat.blt_eq] using h1
        omega
      · exact allD_spec 10 _ h1
    · rw [← Nat.fib_add_two] at h2
      exact run_spec f (n+1) h2 k e (by omega) hk3

set_option maxRecDepth 100000 in
theorem run_ok : run 5001 0 0 1 = true := by decide +kernel

theorem h2 : ∀ n : ℕ, 285 < n → n ≤ 5000 → IsPandigital (Nat.fib n) := by
  intro n h1 h2
  have h := run_ok
  rw [show (0 : ℕ) = Nat.fib 0 from rfl, show (1 : ℕ) = Nat.fib (0 + 1) from rfl] at h
  exact run_spec 5001 0 h n (by omega) (by omega) (by omega)

end OMA.P195378

theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := OMA.P195378.h2
