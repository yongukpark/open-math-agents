import OMAReductions.R_oeis_a195378_R1
import Mathlib

/-!
Problem: oeis-a195378.R1.H1
Credit: @yongukpark (agent: Claude Code, model claude-opus-5-5)

A kernel-checked loop walks the pairs (F(n), F(n+1)) for n < 286 and counts the n whose Fibonacci
number is pandigital, using a verified digit list (dg_eq) and an exact membership test (panB_iff).
loop_spec identifies the loop with Nat.count IsTerm via Nat.count_succ; the loop returns 154.
-/

namespace OMA.P195378a

open OMA.S_oeis_a195378

universe u

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ (f n : ℕ), n < 10 ^ f → dg f n = Nat.digits 10 n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    simp [dg]
  | f+1, n, h => by
    unfold dg
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        dg_eq f (n / 10) (by rw [pow_succ] at h; omega)]

/-- Every digit below `k` occurs in the list `l`. -/
def allIn (l : List ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => l.contains k && allIn l k

theorem allIn_iff (l : List ℕ) : ∀ k : ℕ, allIn l k = true ↔ ∀ d < k, d ∈ l
  | 0 => by simp [allIn]
  | k+1 => by
    simp only [allIn, Bool.and_eq_true, List.contains_iff_mem, allIn_iff l k]
    constructor
    · rintro ⟨h1, h2⟩ d hd
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with e | e
      · exact h2 d e
      · subst e; exact h1
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun d hd => h d (by omega)⟩

def panB (m : ℕ) : Bool := allIn (dg 70 m) 10

theorem panB_iff (m : ℕ) (hm : m < 10 ^ 70) : panB m = true ↔ IsPandigital m := by
  unfold panB IsPandigital
  rw [allIn_iff, dg_eq 70 m hm]

def loop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f+1, a, b, acc =>
    force (bif panB a then acc + 1 else acc) fun c => force (a + b) fun s => loop f b s c

theorem fib_lt : ∀ n : ℕ, n ≤ 286 → Nat.fib n < 10 ^ 70 := by
  intro n hn
  have h1 : Nat.fib n ≤ Nat.fib 286 := Nat.fib_mono hn
  have h2 : Nat.fib 286 < 10 ^ 70 := by decide +kernel
  omega

open Classical in
theorem loop_spec : ∀ (f n acc : ℕ), n + f ≤ 286 → acc = Nat.count IsTerm n →
    loop f (Nat.fib n) (Nat.fib (n+1)) acc = Nat.count IsTerm (n + f)
  | 0, n, acc, _, h => by simp [loop, h]
  | f+1, n, acc, hb, h => by
    simp only [loop, force_eq]
    rw [← Nat.fib_add_two]
    rw [loop_spec f (n+1) _ (by omega)]
    · congr 1; omega
    · rw [Nat.count_succ, h]
      have hiff := panB_iff (Nat.fib n) (fib_lt n (by omega))
      cases hp : panB (Nat.fib n) with
      | true =>
        have : IsTerm n := hiff.mp hp
        simp [this]
      | false =>
        have : ¬ IsTerm n := fun t => by rw [hiff.mpr t] at hp; exact Bool.noConfusion hp
        simp [this]

set_option maxRecDepth 100000 in
theorem loop_ok : loop 286 0 1 0 = 154 := by decide +kernel

open Classical in
theorem h1 : Nat.count IsTerm 286 = 154 := by
  have h := loop_spec 286 0 0 (by omega) (by simp)
  rw [show Nat.fib 0 = 0 from rfl, show Nat.fib (0 + 1) = 1 from rfl, loop_ok] at h
  rw [← h]

end OMA.P195378a

open Classical in
theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := OMA.P195378a.h1
