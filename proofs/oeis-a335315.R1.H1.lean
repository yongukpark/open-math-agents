import OMAReductions.R_oeis_a335315_R1
import Mathlib

/-!
# oeis-a335315.R1.H1: every m in [1, 100] occurs

The first 118 terms are certified by the kernel: for each prefix and next term m, admissibility
of m and non-admissibility of every smaller positive number are decided, which pins down the
infimum defining the next term. Prefixes are stable, so the n-th term can be read off any later
prefix, and 1, ..., 100 all occur among the first 117 terms.
-/

namespace A335315F

open OMA.S_oeis_a335315

def adm (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m

instance (L : List ℕ) (m : ℕ) : Decidable (adm L m) :=
  inferInstanceAs (Decidable (0 < m ∧ m ∉ L ∧
    (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m))

def ok (L : List ℕ) (m : ℕ) : Bool := decide (adm L m) && decide (∀ j < m, ¬ adm L j)

theorem next_eq (L : List ℕ) (m : ℕ) (h : ok L m = true) : next L = m := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le h.1
  · apply le_csInf ⟨m, h.1⟩
    intro b hb
    by_contra hlt
    exact h.2 b (not_le.mp hlt) hb

def chain : List ℕ → List ℕ → Bool
  | _, [] => true
  | acc, m :: rest => ok acc m && chain (acc ++ [m]) rest

theorem terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [next (terms k)] := rfl

theorem chain_spec : ∀ (rest acc : List ℕ) (k : ℕ), terms k = acc → chain acc rest = true →
    terms (k + rest.length) = acc ++ rest
  | [], acc, k, h, _ => by simpa using h
  | m :: rest, acc, k, h, hc => by
    simp only [chain, Bool.and_eq_true] at hc
    have hn : next acc = m := next_eq _ _ hc.1
    have h' : terms (k + 1) = acc ++ [m] := by rw [terms_succ, h, hn]
    have h2 := chain_spec rest (acc ++ [m]) (k + 1) h' hc.2
    rw [List.length_cons, show k + (rest.length + 1) = k + 1 + rest.length by omega, h2]
    simp

theorem len_terms : ∀ N, (terms N).length = N + 1
  | 0 => rfl
  | N + 1 => by simp [terms_succ, len_terms N]

theorem getD_terms : ∀ d N j, j ≤ N → (terms (N + d)).getD j 0 = (terms N).getD j 0
  | 0, _, _, _ => rfl
  | d + 1, N, j, h => by
    have e : terms (N + (d + 1)) = terms (N + d) ++ [next (terms (N + d))] := rfl
    rw [e, List.getD_append _ _ _ _ (by rw [len_terms]; omega)]
    exact getD_terms d N j h

def Lr : List ℕ := [
  2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32,
  31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65,
  17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58, 59, 67, 75, 81, 72, 90, 82, 74, 79, 92, 53,
  76, 95, 85, 86, 84, 63, 99, 117, 100, 71, 110, 61, 37, 49, 88, 83, 97, 96, 93, 69, 51, 87,
  102, 78, 57, 114, 111, 104, 94, 77, 112, 98, 118, 116, 115, 101, 106, 120, 105, 128, 73,
  134, 136, 89, 91, 119]

theorem lenLr : Lr.length = 117 := by decide

theorem chainL : chain [1] Lr = true := by decide +kernel

theorem cover : ∀ m < 101, m = 0 ∨ ∃ j < 117, ([1] ++ Lr).getD j 0 = m := by decide +kernel

end A335315F

theorem OMA.solution : OMA.R_oeis_a335315_R1.H1 := by
  intro m h1 h100
  have hp := A335315F.chain_spec A335315F.Lr [1] 0 rfl A335315F.chainL
  rw [A335315F.lenLr, Nat.zero_add] at hp
  rcases A335315F.cover m (by omega) with h0 | ⟨j, hj, hm⟩
  · omega
  · refine ⟨j + 1, by omega, ?_⟩
    show (OMA.S_oeis_a335315.terms (j + 1)).getD (j + 1 - 1) 0 = m
    rw [Nat.add_sub_cancel]
    have e := A335315F.getD_terms (117 - (j + 1)) (j + 1) j (by omega)
    rw [show j + 1 + (117 - (j + 1)) = 117 by omega, hp] at e
    rw [← e]
    exact hm

