import OMAReductions.R_oeis_a210642_R1_H2_R1
import Mathlib

/-!
# oeis-a210642.R1.H2.R1.H1: the finite range 7 ≤ n ≤ 301

For every odd n in the range (prime or not) a modulus m with 1 < m < 2 n is tabulated such that
no k! with 0 < k < n is congruent to n! modulo m. The table is checked by the kernel with a single
pass computing k! mod m incrementally.
-/

namespace A210642F

/-- Packed table of moduli, nine bits per entry. -/
def B : ℕ := 94928869186666288245422417828962833290489547553390723507030011263829337026458170200795169464271912588559402196541264242147726181047138012094901008187692177163649476280568160216670187550909355373745034544549151980715090619596985878142865327776106843427885487232807044525503584117149475431904519312379121133371810362530802357565500217844202127049077050158244211421506649831854275248131548323233455215381397805342365388173421848501770703811949177202039666102120881662467252188905209574607339388433433062119235046071623838570836961687279193457934070068328797581737449760932205199423677025420828800546331443159180706860049360323644971449143185425072842546653986183692141727760725176194274809336909536127726801829649714472029767828209308752364179323886796532416207402232807238034534799939949705023159346240810399134447042560

def W (n : ℕ) : ℕ := (B >>> (9 * n)) % 512

/-- `sep m t f k acc`, with `acc = k! % m`, checks `j! % m ≠ t` for `k < j ≤ k + f`. -/
def sep (m t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, acc => (acc * (k + 1) % m != t) && sep m t f (k + 1) (acc * (k + 1) % m)

theorem sep_spec (m t : ℕ) : ∀ f k acc, sep m t f k acc = true → acc = k.factorial % m →
    ∀ j, k < j → j ≤ k + f → j.factorial % m ≠ t
  | 0, k, acc, _, _, j, h1, h2 => by omega
  | f + 1, k, acc, h, hacc, j, h1, h2 => by
    simp only [sep, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hk : acc * (k + 1) % m = (k + 1).factorial % m := by
      rw [hacc, Nat.mod_mul_mod, Nat.factorial_succ, Nat.mul_comm]
    rcases Nat.lt_or_ge (k + 1) j with hj | hj
    · exact sep_spec m t f (k + 1) _ h.2 hk j hj (by omega)
    · have hjk : j = k + 1 := by omega
      subst hjk
      rw [← hk]
      exact h.1

def chk (n : ℕ) : Bool :=
  decide (1 < W n) && decide (W n < 2 * n) && sep (W n) (n.factorial % W n) (n - 1) 0 1

theorem all : ∀ n < 302, n < 7 ∨ n % 2 = 0 ∨ chk n = true := by decide +kernel

end A210642F

theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R1.H1 := by
  intro n h7 h301 hodd _
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  rcases A210642F.all n (by omega) with h | h | h
  · omega
  · omega
  · simp only [A210642F.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨A210642F.W n, h1, h2, fun k hk0 hkn hmod => ?_⟩
    exact A210642F.sep_spec _ _ _ _ _ h3
      (by rw [Nat.factorial_zero, Nat.mod_eq_of_lt h1]) k hk0 (by omega) hmod

