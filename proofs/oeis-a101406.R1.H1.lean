import OMAReductions.R_oeis_a101406_R1
import Mathlib

/-!
# oeis-a101406.R1.H1: a prime k^n (k^n - 1) - 1 for 1 ≤ n ≤ 100

For each n an explicit k is given. N + 1 = k^n (k^n - 1) has the fully factored divisor
F = k^n q^e (q a prime of k - 1, q^e a power dividing k^n - 1) with (F - 1)^2 > N, so primality
of N follows from the N+1 test: for a Lucas sequence U, U_{N+1} = 0 (mod N) and
gcd(U_{(N+1)/r}, N) = 1 for every prime r of F. The test is proved here from the Lucas identities,
the law of apparition (D Q U_{p-1} U_{p+1} = 0 mod p, via Frobenius in the quadratic extension
ring) and the rank of apparition; the sequence is evaluated in the kernel by a verified binary
ladder.
-/

namespace A101406H1

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)


def mpow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    bif Nat.beq e 0 then 1
    else bif Nat.beq (e % 2) 1 then mpow a p f (e/2) * mpow a p f (e/2) % p * a % p
    else mpow a p f (e/2) * mpow a p f (e/2) % p

theorem mpow_spec (a p : ℕ) (hp : 1 < p) : ∀ (f e : ℕ), e < 2^f → mpow a p f e = a^e % p
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this
    simp [mpow, Nat.mod_eq_of_lt hp]
  | f+1, e, h => by
    unfold mpow
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := (beq_iff _ _).mp h0
      subst this
      simp [Nat.mod_eq_of_lt hp]
    | false =>
      have ih := mpow_spec a p hp f (e/2) (by rw [pow_succ] at h; omega)
      rw [cond_false, ih]
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := (beq_iff _ _).mp h1
        have he : e = e/2 + e/2 + 1 := by omega
        rw [cond_true]
        conv_rhs => rw [he, pow_succ, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]
      | false =>
        have hev : e % 2 ≠ 1 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1; exact Bool.noConfusion h1
        have he : e = e/2 + e/2 := by omega
        rw [cond_false]
        conv_rhs => rw [he, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]

def chk2 (p a : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 p && (Nat.blt p (2^200) && (Nat.beq (L.prod) (p-1) &&
    (Nat.beq (mpow a p 200 (p-1)) 1 &&
      L.all (fun q => !(Nat.beq (mpow a p 200 ((p-1)/q)) 1)))))

theorem of_chk2 {p a : ℕ} {L : List ℕ} (hL : ∀ q ∈ L, q.Prime) (h : chk2 p a L = true) :
    p.Prime := by
  unfold chk2 at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h200, hprod, hpow, hne⟩ := h
  have hlt : p - 1 < 2^200 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [mpow_spec a p h1 200 _ hlt] at hpow
    have : ((a^(p-1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hpow, Nat.mod_eq_of_lt h1]
    simpa using this
  · intro q hq hqd
    have hqL : q ∈ L := by
      rw [← hprod] at hqd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
      rw [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).mp hqr]
      exact hr
    have hq' := hne q hqL
    have hlt' : (p-1)/q < 2^200 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [mpow_spec a p h1 200 _ hlt'] at hq'
    intro hcon
    have h2 : ((a^((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hcon
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1] at h2
    rw [(beq_iff _ _).mpr h2] at hq'
    exact Bool.noConfusion hq'

theorem all_prime_of {D L : List ℕ} (hD : ∀ q ∈ D, q.Prime)
    (h : (L.all fun q => D.contains q) = true) : ∀ q ∈ L, q.Prime := by
  intro q hq
  rw [List.all_eq_true] at h
  exact hD q (List.contains_iff_mem.mp (h q hq))


/- N+1 primality test via Lucas sequences: identities, the law of apparition proved in
`AdjoinRoot`, the rank-of-apparition argument, and a verified binary ladder. -/

/-- The pair `(U_k, U_{k+1})` of the Lucas sequence with parameters `P`, `Q`. -/
def luc {R : Type*} [CommRing R] (P Q : R) : ℕ → R × R
  | 0 => (0, 1)
  | k+1 => ((luc P Q k).2, P * (luc P Q k).2 - Q * (luc P Q k).1)

def U {R : Type*} [CommRing R] (P Q : R) (k : ℕ) : R := (luc P Q k).1

section ring
variable {R : Type*} [CommRing R] (P Q : R)

theorem U_zero : U P Q 0 = 0 := rfl
theorem U_one : U P Q 1 = 1 := rfl
theorem luc_snd (k : ℕ) : (luc P Q k).2 = U P Q (k + 1) := rfl
theorem U_succ2 (k : ℕ) : U P Q (k + 2) = P * U P Q (k + 1) - Q * U P Q k := rfl

theorem U_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    f (U P Q k) = U (f P) (f Q) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [U_zero]
    | 1 => simp [U_one]
    | k+2 => rw [U_succ2, U_succ2, map_sub, map_mul, map_mul, ih (k+1) (by omega), ih k (by omega)]

/-- Addition formula. -/
theorem U_add (m : ℕ) : ∀ n : ℕ,
    U P Q (m + n + 1) = U P Q (m + 1) * U P Q (n + 1) - Q * U P Q m * U P Q n ∧
    U P Q (m + n + 2) = U P Q (m + 1) * U P Q (n + 2) - Q * U P Q m * U P Q (n + 1)
  | 0 => by
    refine ⟨by simp [U_zero, U_one], ?_⟩
    rw [show m + 0 + 2 = m + 2 from rfl, U_succ2, U_succ2, U_one, U_zero]
    ring
  | n+1 => by
    obtain ⟨h1, h2⟩ := U_add m n
    refine ⟨h2, ?_⟩
    rw [show m + (n + 1) + 2 = (m + n + 1) + 2 from by ring, U_succ2,
      show m + n + 1 + 1 = m + n + 2 from rfl, h1, h2,
      show n + 1 + 2 = (n + 1) + 2 from rfl, U_succ2 P Q (n + 1), U_succ2 P Q n]
    ring

theorem U_double (k : ℕ) : U P Q (2 * k) = U P Q k * (2 * U P Q (k + 1) - P * U P Q k) := by
  cases k with
  | zero => simp [U_zero]
  | succ j =>
    have h := (U_add P Q (j + 1) j).1
    rw [show 2 * (j + 1) = j + 1 + j + 1 from by ring, h, U_succ2]
    ring

theorem U_double_succ (k : ℕ) : U P Q (2 * k + 1) = U P Q (k + 1) ^ 2 - Q * U P Q k ^ 2 := by
  have h := (U_add P Q k k).1
  rw [show 2 * k + 1 = k + k + 1 from by ring, h]
  ring

theorem U_norm : ∀ n : ℕ,
    U P Q (n + 1) ^ 2 - P * U P Q (n + 1) * U P Q n + Q * U P Q n ^ 2 = Q ^ n
  | 0 => by simp [U_zero, U_one]
  | n+1 => by
    have h := U_norm n
    rw [U_succ2, pow_succ Q n, ← h]
    ring

theorem binet (a b : R) : ∀ k : ℕ,
    (a - b) * U (a + b) (a * b) k = a ^ k - b ^ k ∧
    (a - b) * U (a + b) (a * b) (k + 1) = a ^ (k + 1) - b ^ (k + 1)
  | 0 => by simp [U_zero, U_one]
  | k+1 => by
    obtain ⟨h1, h2⟩ := binet a b k
    refine ⟨h2, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, U_succ2]
    linear_combination (a + b) * h2 - a * b * h1

end ring

section field
variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial in
/-- Law of apparition: `D Q U_{p-1} U_{p+1} = 0` in `ZMod p`. -/
theorem apparition (P Q : ZMod p) :
    (P ^ 2 - 4 * Q) * Q * U P Q (p - 1) * U P Q (p + 1) = 0 := by
  classical
  let f : (ZMod p)[X] := X ^ 2 - C P * X + C Q
  have hdeg : f.natDegree = 2 := by
    simp only [f]
    compute_degree!
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hf0 : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hfne, hdeg]
    norm_num
  let ι : ZMod p →+* AdjoinRoot f := AdjoinRoot.of f
  have hinj : Function.Injective ι := AdjoinRoot.of.injective_of_degree_ne_zero hf0
  have : CharP (AdjoinRoot f) p := charP_of_injective_ringHom hinj p
  let a : AdjoinRoot f := AdjoinRoot.root f
  let b : AdjoinRoot f := ι P - a
  have hroot : a ^ 2 - ι P * a + ι Q = 0 := by
    have h := AdjoinRoot.eval₂_root f
    simpa [f, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow] using h
  have hs : a + b = ι P := by simp [b]
  have hpq : a * b = ι Q := by
    simp only [b]
    linear_combination -hroot
  have hU : ∀ k, ι (U P Q k) = U (a + b) (a * b) k := by
    intro k
    rw [U_map, hs, hpq]
  have hA : a ^ p + b ^ p = a + b := by
    rw [← add_pow_char, hs, ← map_pow, ZMod.pow_card]
  have hB : a ^ p * b ^ p = a * b := by
    rw [← mul_pow, hpq, ← map_pow, ZMod.pow_card]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  have b1 := (binet a b (p + 1)).1
  have b2 := (binet a b (p - 1)).1
  have e1 : a ^ (p - 1) * a = a ^ p := by rw [← pow_succ, hp1]
  have e2 : b ^ (p - 1) * b = b ^ p := by rw [← pow_succ, hp1]
  have c1 : (a - b) * U (a + b) (a * b) (p + 1) = a ^ p * a - b ^ p * b := by
    rw [b1, pow_succ, pow_succ]
  have c2 : (a - b) * (a * b) * U (a + b) (a * b) (p - 1) = a ^ p * b - b ^ p * a := by
    have e : (a - b) * (a * b) * U (a + b) (a * b) (p - 1) =
        (a * b) * ((a - b) * U (a + b) (a * b) (p - 1)) := by ring
    rw [e, b2]
    linear_combination b * e1 - a * e2
  have key : ι ((P ^ 2 - 4 * Q) * Q * U P Q (p - 1) * U P Q (p + 1)) = 0 := by
    simp only [map_mul, map_sub, map_pow, hU, map_ofNat]
    rw [← hs, ← hpq]
    calc ((a + b) ^ 2 - 4 * (a * b)) * (a * b) * U (a + b) (a * b) (p - 1) *
          U (a + b) (a * b) (p + 1)
        = ((a - b) * (a * b) * U (a + b) (a * b) (p - 1)) *
          ((a - b) * U (a + b) (a * b) (p + 1)) := by ring
      _ = (a ^ p * b - b ^ p * a) * (a ^ p * a - b ^ p * b) := by rw [c1, c2]
      _ = 0 := by
        linear_combination (a * b * (a ^ p + b ^ p + a + b)) * hA - (a + b) ^ 2 * hB
  exact hinj (by rw [key, map_zero])

theorem mul_closed (P Q : ZMod p) (ρ : ℕ) (hρ : 0 < ρ) (h0 : U P Q ρ = 0) :
    ∀ t : ℕ, U P Q (ρ * t) = 0
  | 0 => by simp [U_zero]
  | t+1 => by
    have ih := mul_closed P Q ρ hρ h0 t
    have h := (U_add P Q (ρ * t) (ρ - 1)).1
    rw [show ρ * t + (ρ - 1) + 1 = ρ * (t + 1) by rw [Nat.mul_succ]; omega,
      show ρ - 1 + 1 = ρ by omega, h0, ih] at h
    rw [h]
    ring

theorem rank_dvd (P Q : ZMod p) (hQ : Q ≠ 0) (ρ : ℕ) (hρ : 0 < ρ) (h0 : U P Q ρ = 0)
    (hmin : ∀ k, 0 < k → k < ρ → U P Q k ≠ 0) (m : ℕ) (hm : U P Q m = 0) : ρ ∣ m := by
  by_contra hnd
  have hr : 0 < m % ρ := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hlt : m % ρ < ρ := Nat.mod_lt _ hρ
  have ha := mul_closed P Q ρ hρ h0 (m / ρ)
  have h := (U_add P Q (ρ * (m / ρ)) (m % ρ - 1)).1
  rw [show ρ * (m / ρ) + (m % ρ - 1) + 1 = m by have := Nat.div_add_mod m ρ; omega,
    show m % ρ - 1 + 1 = m % ρ by omega, hm, ha] at h
  have h' : U P Q (ρ * (m / ρ) + 1) * U P Q (m % ρ) = 0 := by
    rw [h]
    ring
  rcases mul_eq_zero.mp h' with h1 | h1
  · have hn := U_norm P Q (ρ * (m / ρ))
    rw [h1, ha] at hn
    have : Q ^ (ρ * (m / ρ)) ≠ 0 := pow_ne_zero _ hQ
    apply this
    rw [← hn]
    ring
  · exact hmin _ hr hlt h1

theorem factor_bound (P Q : ZMod p) (hQ : Q ≠ 0) (hD : P ^ 2 - 4 * Q ≠ 0)
    (M : ℕ) (hM : U P Q M = 0) (hMpos : 0 < M) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime)
    (hLM : L.prod ∣ M) (hq : ∀ q ∈ L, U P Q (M / q) ≠ 0) : L.prod ≤ p + 1 := by
  classical
  have hex : ∃ k, 0 < k ∧ U P Q k = 0 := ⟨M, hMpos, hM⟩
  obtain ⟨hρpos, hρ0⟩ := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < Nat.find hex → U P Q k ≠ 0 :=
    fun k hk hlt h => Nat.find_min hex hlt ⟨hk, h⟩
  have hdvd := rank_dvd P Q hQ (Nat.find hex) hρpos hρ0 hmin
  obtain ⟨t, ht⟩ := hdvd M hM
  have hcop : Nat.Coprime L.prod t := by
    rw [Nat.coprime_list_prod_left_iff]
    intro q hqL
    have hqp := hL q hqL
    rw [Nat.Prime.coprime_iff_not_dvd hqp]
    rintro ⟨s, hs⟩
    have e : M / q = Nat.find hex * s := by
      rw [ht, hs, show Nat.find hex * (q * s) = q * (Nat.find hex * s) by ring,
        Nat.mul_div_cancel_left _ hqp.pos]
    exact hq q hqL (by rw [e]; exact mul_closed P Q _ hρpos hρ0 s)
  have hFρ : L.prod ∣ Nat.find hex :=
    hcop.dvd_of_dvd_mul_right (by rw [← ht]; exact hLM)
  have happ := apparition P Q
  have h2 : U P Q (p - 1) = 0 ∨ U P Q (p + 1) = 0 := by
    rcases mul_eq_zero.mp happ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hD
        · exact absurd h hQ
      · exact Or.inl h
    · exact Or.inr h
  have hρle : Nat.find hex ≤ p + 1 := by
    rcases h2 with h | h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) (hdvd _ h)
      omega
    · exact Nat.le_of_dvd (Nat.succ_pos p) (hdvd _ h)
  exact (Nat.le_of_dvd hρpos hFρ).trans hρle

end field


/-- Packed pair `U_k * N + U_{k+1}` of residues modulo `N`, by a binary ladder. -/
def lad (P Q N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % N
  | f+1, k =>
    bif Nat.beq k 0 then 1 % N
    else
      force (lad P Q N f (k / 2)) fun c => force (c / N) fun a => force (c % N) fun b =>
        force (a * (2 * b + (N - P % N) * a) % N) fun u2 =>
        force ((b * b + (N - Q % N) * (a * a % N)) % N) fun u3 =>
          bif Nat.beq (k % 2) 0 then u2 * N + u3
          else u3 * N + (P * u3 + (N - Q % N) * u2) % N

theorem cast_neg_mod (N x : ℕ) (h : 0 < N) : ((N - x % N : ℕ) : ZMod N) = -(x : ZMod N) := by
  rw [Nat.cast_sub (Nat.mod_lt _ h).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem pack_div (N u v : ℕ) (hv : v < N) : (u * N + v) / N = u := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]

theorem pack_mod (N u v : ℕ) (hv : v < N) : (u * N + v) % N = v := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem lad_spec (P Q N : ℕ) (hN : 1 < N) : ∀ (f k : ℕ), k < 2 ^ f →
    ((lad P Q N f k / N : ℕ) : ZMod N) = U (P : ZMod N) (Q : ZMod N) k ∧
    ((lad P Q N f k % N : ℕ) : ZMod N) = U (P : ZMod N) (Q : ZMod N) (k + 1)
  | 0, k, h => by
    have hk : k = 0 := by simpa using h
    subst hk
    have h1 : 1 % N = 1 := Nat.mod_eq_of_lt hN
    simp [lad, h1, Nat.div_eq_of_lt hN, Nat.mod_eq_of_lt hN, U_zero, U_one]
  | f+1, k, h => by
    unfold lad
    cases h0 : Nat.beq k 0 with
    | true =>
      have hk : k = 0 := (beq_iff _ _).mp h0
      subst hk
      have h1 : 1 % N = 1 := Nat.mod_eq_of_lt hN
      simp [h1, Nat.div_eq_of_lt hN, Nat.mod_eq_of_lt hN, U_zero, U_one]
    | false =>
      obtain ⟨ia, ib⟩ := lad_spec P Q N hN f (k / 2) (by rw [pow_succ] at h; omega)
      rw [cond_false]
      simp only [force_eq]
      set a := lad P Q N f (k / 2) / N with ha
      set b := lad P Q N f (k / 2) % N with hb
      have hpos : 0 < N := by omega
      have e2 : ((a * (2 * b + (N - P % N) * a) % N : ℕ) : ZMod N) =
          U (P : ZMod N) (Q : ZMod N) (2 * (k / 2)) := by
        rw [ZMod.natCast_mod, U_double, ← ia, ← ib]
        push_cast [cast_neg_mod N P hpos]
        ring
      have e3 : (((b * b + (N - Q % N) * (a * a % N)) % N : ℕ) : ZMod N) =
          U (P : ZMod N) (Q : ZMod N) (2 * (k / 2) + 1) := by
        rw [ZMod.natCast_mod, U_double_succ, ← ia, ← ib]
        push_cast [cast_neg_mod N Q hpos, ZMod.natCast_mod]
        ring
      have l2 : a * (2 * b + (N - P % N) * a) % N < N := Nat.mod_lt _ hpos
      have l3 : (b * b + (N - Q % N) * (a * a % N)) % N < N := Nat.mod_lt _ hpos
      cases h1 : Nat.beq (k % 2) 0 with
      | true =>
        have hev : k % 2 = 0 := (beq_iff _ _).mp h1
        have hk : 2 * (k / 2) = k := by omega
        rw [cond_true, pack_div N _ _ l3, pack_mod N _ _ l3, e2, e3, hk]
        exact ⟨rfl, rfl⟩
      | false =>
        have hod : k % 2 ≠ 0 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1
          exact Bool.noConfusion h1
        have hk : 2 * (k / 2) + 1 = k := by omega
        have l4 : (P * ((b * b + (N - Q % N) * (a * a % N)) % N) +
            (N - Q % N) * (a * (2 * b + (N - P % N) * a) % N)) % N < N := Nat.mod_lt _ hpos
        rw [cond_false, pack_div N _ _ l4, pack_mod N _ _ l4, e3, hk]
        refine ⟨rfl, ?_⟩
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, e3, e2, cast_neg_mod N Q hpos, hk,
          show k + 1 = (2 * (k / 2)) + 2 by omega, U_succ2,
          show 2 * (k / 2) + 1 = k by omega]
        ring

/-- The N+1 test: `L` is a list of primes whose product `F` divides `N + 1` and has
`(F - 1)^2 > N`; `U_{N+1} = 0 (mod N)` and `gcd (U_{(N+1)/q}, N) = 1` for each `q` in `L`. -/
def lchk (N P Q F : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 N && (Nat.blt (N + 1) (2 ^ F) && (Nat.beq (Nat.gcd N Q) 1 &&
    (Nat.beq (Nat.gcd N ((P * P + 4 * (N - Q % N)) % N)) 1 &&
    (Nat.beq ((N + 1) % L.prod) 0 && (Nat.blt N ((L.prod - 1) * (L.prod - 1)) &&
    (Nat.beq (lad P Q N F (N + 1) / N) 0 &&
      L.dedup.all (fun q => Nat.beq (Nat.gcd (lad P Q N F ((N + 1) / q) / N) N) 1)))))))

theorem of_lchk {N P Q F : ℕ} {L : List ℕ} (hL : ∀ q ∈ L, q.Prime)
    (h : lchk N P Q F L = true) : N.Prime := by
  unfold lchk at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff, List.all_eq_true] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  by_contra hnp
  have hp : (N.minFac).Prime := Nat.minFac_prime (by omega)
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact (N.minFac).Prime := ⟨hp⟩
  have hU : ∀ k, (ZMod.castHom hpN (ZMod N.minFac)) (U (P : ZMod N) (Q : ZMod N) k) =
      U (P : ZMod N.minFac) (Q : ZMod N.minFac) k := by
    intro k
    rw [U_map]
    simp
  have hnd : ∀ x : ℕ, Nat.gcd N x = 1 → (x : ZMod N.minFac) ≠ 0 := by
    intro x hx h0
    have h1 : N.minFac ∣ x := (ZMod.natCast_eq_zero_iff x _).mp h0
    have h2 : N.minFac ∣ Nat.gcd N x := Nat.dvd_gcd hpN h1
    rw [hx] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hQ : (Q : ZMod N.minFac) ≠ 0 := hnd Q c3
  have hD : (P : ZMod N.minFac) ^ 2 - 4 * (Q : ZMod N.minFac) ≠ 0 := by
    have h1 := hnd _ c4
    rw [Ne, ZMod.natCast_eq_zero_iff] at h1
    intro h0
    apply h1
    have h2 : N.minFac ∣ (P * P + 4 * (N - Q % N)) := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hN0 : (N : ZMod N.minFac) = 0 := (ZMod.natCast_eq_zero_iff N _).mpr hpN
      have hm : ((Q % N : ℕ) : ZMod N.minFac) = (Q : ZMod N.minFac) := by
        have e : Q % N + N * (Q / N) = Q := Nat.mod_add_div Q N
        have e' := congrArg (fun z : ℕ => (z : ZMod N.minFac)) e
        simp only [Nat.cast_add, Nat.cast_mul, hN0, zero_mul, add_zero] at e'
        exact e'
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ (by omega)).le,
        hN0, hm]
      linear_combination h0
    exact (Nat.dvd_mod_iff hpN).mpr h2
  have hM : U (P : ZMod N.minFac) (Q : ZMod N.minFac) (N + 1) = 0 := by
    have h1 := (lad_spec P Q N c1 F (N + 1) c2).1
    rw [c7, Nat.cast_zero] at h1
    rw [← hU, ← h1, map_zero]
  have hq : ∀ q ∈ L, U (P : ZMod N.minFac) (Q : ZMod N.minFac) ((N + 1) / q) ≠ 0 := by
    intro q hqL
    have hlt : (N + 1) / q < 2 ^ F := lt_of_le_of_lt (Nat.div_le_self _ _) c2
    have h1 := (lad_spec P Q N c1 F ((N + 1) / q) hlt).1
    have h2 := hnd _ (by rw [Nat.gcd_comm]; exact c8 q (List.mem_dedup.mpr hqL))
    rw [← hU, ← h1, map_natCast]
    exact h2
  have hb := factor_bound (P : ZMod N.minFac) (Q : ZMod N.minFac) hQ hD (N + 1) hM
    (Nat.succ_pos N) L hL (Nat.dvd_of_mod_eq_zero c5) hq
  have h3 : (L.prod - 1) * (L.prod - 1) ≤ N.minFac * N.minFac :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq] at hsq
  omega


theorem pr_2 : Nat.Prime 2 := (isP_iff 2 (by norm_num)).mp (by decide +kernel)

theorem pr_19 : Nat.Prime 19 := (isP_iff 19 (by norm_num)).mp (by decide +kernel)

theorem pr_3 : Nat.Prime 3 := (isP_iff 3 (by norm_num)).mp (by decide +kernel)

theorem pr_5 : Nat.Prime 5 := (isP_iff 5 (by norm_num)).mp (by decide +kernel)

theorem pr_7 : Nat.Prime 7 := (isP_iff 7 (by norm_num)).mp (by decide +kernel)

theorem pr_11 : Nat.Prime 11 := (isP_iff 11 (by norm_num)).mp (by decide +kernel)

theorem pr_43 : Nat.Prime 43 := (isP_iff 43 (by norm_num)).mp (by decide +kernel)

theorem pr_83 : Nat.Prime 83 := (isP_iff 83 (by norm_num)).mp (by decide +kernel)

theorem pr_31 : Nat.Prime 31 := (isP_iff 31 (by norm_num)).mp (by decide +kernel)

theorem pr_61 : Nat.Prime 61 := (isP_iff 61 (by norm_num)).mp (by decide +kernel)

theorem pr_127 : Nat.Prime 127 := (isP_iff 127 (by norm_num)).mp (by decide +kernel)

theorem pr_89 : Nat.Prime 89 := (isP_iff 89 (by norm_num)).mp (by decide +kernel)

theorem pr_37 : Nat.Prime 37 := (isP_iff 37 (by norm_num)).mp (by decide +kernel)

theorem pr_311 : Nat.Prime 311 := (isP_iff 311 (by norm_num)).mp (by decide +kernel)

theorem pr_59 : Nat.Prime 59 := (isP_iff 59 (by norm_num)).mp (by decide +kernel)

theorem pr_71 : Nat.Prime 71 := (isP_iff 71 (by norm_num)).mp (by decide +kernel)

theorem pr_241 : Nat.Prime 241 := (isP_iff 241 (by norm_num)).mp (by decide +kernel)

theorem pr_331 : Nat.Prime 331 := (isP_iff 331 (by norm_num)).mp (by decide +kernel)

theorem pr_151 : Nat.Prime 151 := (isP_iff 151 (by norm_num)).mp (by decide +kernel)

theorem pr_13 : Nat.Prime 13 := (isP_iff 13 (by norm_num)).mp (by decide +kernel)

theorem pr_139 : Nat.Prime 139 := (isP_iff 139 (by norm_num)).mp (by decide +kernel)

theorem pr_23 : Nat.Prime 23 := (isP_iff 23 (by norm_num)).mp (by decide +kernel)

theorem pr_157 : Nat.Prime 157 := (isP_iff 157 (by norm_num)).mp (by decide +kernel)

theorem pr_41 : Nat.Prime 41 := (isP_iff 41 (by norm_num)).mp (by decide +kernel)

theorem pr_103 : Nat.Prime 103 := (isP_iff 103 (by norm_num)).mp (by decide +kernel)

theorem pr_211 : Nat.Prime 211 := (isP_iff 211 (by norm_num)).mp (by decide +kernel)

theorem pr_421 : Nat.Prime 421 := (isP_iff 421 (by norm_num)).mp (by decide +kernel)

theorem pr_227 : Nat.Prime 227 := (isP_iff 227 (by norm_num)).mp (by decide +kernel)

theorem pr_179 : Nat.Prime 179 := (isP_iff 179 (by norm_num)).mp (by decide +kernel)

theorem pr_137 : Nat.Prime 137 := (isP_iff 137 (by norm_num)).mp (by decide +kernel)

theorem pr_79 : Nat.Prime 79 := (isP_iff 79 (by norm_num)).mp (by decide +kernel)

theorem pr_359 : Nat.Prime 359 := (isP_iff 359 (by norm_num)).mp (by decide +kernel)

theorem pr_29 : Nat.Prime 29 := (isP_iff 29 (by norm_num)).mp (by decide +kernel)

theorem pr_47 : Nat.Prime 47 := (isP_iff 47 (by norm_num)).mp (by decide +kernel)

theorem pr_197 : Nat.Prime 197 := (isP_iff 197 (by norm_num)).mp (by decide +kernel)

theorem pr_113 : Nat.Prime 113 := (isP_iff 113 (by norm_num)).mp (by decide +kernel)

theorem pr_107 : Nat.Prime 107 := (isP_iff 107 (by norm_num)).mp (by decide +kernel)


theorem pn_1 : (3 ^ 1 * (3 ^ 1 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

theorem pn_2 : (3 ^ 2 * (3 ^ 2 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

theorem pn_3 : (3 ^ 3 * (3 ^ 3 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

theorem pn_4 : (5 ^ 4 * (5 ^ 4 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

theorem pn_5 : (4 ^ 5 * (4 ^ 5 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

theorem pn_6 : (3 ^ 6 * (3 ^ 6 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

theorem pn_7 : (3 ^ 7 * (3 ^ 7 - 1) - 1).Prime := (isP_iff _ (by norm_num)).mp (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_8 : (19 ^ 8 * (19 ^ 8 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 69) (L := (List.replicate 8 19 ++ List.replicate 5 2)) (all_prime_of (D := [2, 19]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_19) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_9 : (4 ^ 9 * (4 ^ 9 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 37) (L := (List.replicate 18 2 ++ List.replicate 3 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_10 : (9 ^ 10 * (9 ^ 10 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 65) (L := (List.replicate 20 3 ++ List.replicate 4 2)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_11 : (45 ^ 11 * (45 ^ 11 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 2) (F := 122) (L := (List.replicate 22 3 ++ List.replicate 11 5 ++ List.replicate 2 2)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_12 : (7 ^ 12 * (7 ^ 12 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 69) (L := (List.replicate 12 7 ++ List.replicate 5 2)) (all_prime_of (D := [2, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_13 : (15 ^ 13 * (15 ^ 13 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 6) (F := 103) (L := (List.replicate 13 3 ++ List.replicate 13 5 ++ List.replicate 1 2)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_14 : (7 ^ 14 * (7 ^ 14 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 80) (L := (List.replicate 14 7 ++ List.replicate 4 2)) (all_prime_of (D := [2, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_15 : (5 ^ 15 * (5 ^ 15 - 1) - 1).Prime :=
  of_lchk (P := 4) (Q := 2) (F := 71) (L := (List.replicate 15 5 ++ List.replicate 2 2)) (all_prime_of (D := [2, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_16 : (5 ^ 16 * (5 ^ 16 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 76) (L := (List.replicate 16 5 ++ List.replicate 6 2)) (all_prime_of (D := [2, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_17 : (44 ^ 17 * (44 ^ 17 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 187) (L := (List.replicate 34 2 ++ List.replicate 17 11 ++ List.replicate 1 43)) (all_prime_of (D := [2, 11, 43]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_43) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_18 : (9 ^ 18 * (9 ^ 18 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 116) (L := (List.replicate 36 3 ++ List.replicate 4 2)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_19 : (4 ^ 19 * (4 ^ 19 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 77) (L := (List.replicate 38 2 ++ List.replicate 1 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_20 : (3 ^ 20 * (3 ^ 20 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 65) (L := (List.replicate 20 3 ++ List.replicate 4 2)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_21 : (84 ^ 21 * (84 ^ 21 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 13) (F := 270) (L := (List.replicate 42 2 ++ List.replicate 21 3 ++ List.replicate 21 7 ++ List.replicate 1 83)) (all_prime_of (D := [2, 3, 7, 83]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_83) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_22 : (62 ^ 22 * (62 ^ 22 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 13) (F := 263) (L := (List.replicate 22 2 ++ List.replicate 22 31 ++ List.replicate 1 61)) (all_prime_of (D := [2, 31, 61]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_31 | exact pr_61) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_23 : (128 ^ 23 * (128 ^ 23 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 323) (L := (List.replicate 161 2 ++ List.replicate 1 127)) (all_prime_of (D := [2, 127]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_127) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_24 : (5 ^ 24 * (5 ^ 24 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 113) (L := (List.replicate 24 5 ++ List.replicate 5 2)) (all_prime_of (D := [2, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_25 : (4 ^ 25 * (4 ^ 25 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 101) (L := (List.replicate 50 2 ++ List.replicate 1 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_26 : (90 ^ 26 * (90 ^ 26 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 11) (F := 339) (L := (List.replicate 26 2 ++ List.replicate 52 3 ++ List.replicate 26 5 ++ List.replicate 1 89)) (all_prime_of (D := [2, 3, 5, 89]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_89) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_27 : (16 ^ 27 * (16 ^ 27 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 217) (L := (List.replicate 108 2 ++ List.replicate 4 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_28 : (37 ^ 28 * (37 ^ 28 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 293) (L := (List.replicate 28 37 ++ List.replicate 4 2)) (all_prime_of (D := [2, 37]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_37) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_29 : (15 ^ 29 * (15 ^ 29 - 1) - 1).Prime :=
  of_lchk (P := 6) (Q := 3) (F := 228) (L := (List.replicate 29 3 ++ List.replicate 29 5 ++ List.replicate 1 2)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_30 : (11 ^ 30 * (11 ^ 30 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 17) (F := 209) (L := (List.replicate 30 11 ++ List.replicate 3 2)) (all_prime_of (D := [2, 11]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_11) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_31 : (311 ^ 31 * (311 ^ 31 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 7) (F := 515) (L := (List.replicate 31 311 ++ List.replicate 1 2)) (all_prime_of (D := [2, 311]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_311) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_32 : (15 ^ 32 * (15 ^ 32 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 13) (F := 252) (L := (List.replicate 32 3 ++ List.replicate 32 5 ++ List.replicate 9 2)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_33 : (295 ^ 33 * (295 ^ 33 - 1) - 1).Prime :=
  of_lchk (P := 6) (Q := 3) (F := 543) (L := (List.replicate 33 5 ++ List.replicate 33 59 ++ List.replicate 1 2)) (all_prime_of (D := [2, 5, 59]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_59) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_34 : (72 ^ 34 * (72 ^ 34 - 1) - 1).Prime :=
  of_lchk (P := 7) (Q := 7) (F := 421) (L := (List.replicate 102 2 ++ List.replicate 68 3 ++ List.replicate 1 71)) (all_prime_of (D := [2, 3, 71]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_71) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_35 : (3 ^ 35 * (3 ^ 35 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 2) (F := 112) (L := (List.replicate 35 3 ++ List.replicate 1 2)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_36 : (3 ^ 36 * (3 ^ 36 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 116) (L := (List.replicate 36 3 ++ List.replicate 4 2)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_37 : (242 ^ 37 * (242 ^ 37 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 587) (L := (List.replicate 37 2 ++ List.replicate 74 11 ++ List.replicate 1 241)) (all_prime_of (D := [2, 11, 241]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_241) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_38 : (331 ^ 38 * (331 ^ 38 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 638) (L := (List.replicate 38 331 ++ List.replicate 3 2)) (all_prime_of (D := [2, 331]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_331) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_39 : (126 ^ 39 * (126 ^ 39 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 546) (L := (List.replicate 39 2 ++ List.replicate 78 3 ++ List.replicate 39 7 ++ List.replicate 3 5)) (all_prime_of (D := [2, 3, 5, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_40 : (64 ^ 40 * (64 ^ 40 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 481) (L := (List.replicate 240 2 ++ List.replicate 2 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_41 : (152 ^ 41 * (152 ^ 41 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 596) (L := (List.replicate 123 2 ++ List.replicate 41 19 ++ List.replicate 1 151)) (all_prime_of (D := [2, 19, 151]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_19 | exact pr_151) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_42 : (11 ^ 42 * (11 ^ 42 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 17) (F := 292) (L := (List.replicate 42 11 ++ List.replicate 3 2)) (all_prime_of (D := [2, 11]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_11) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_43 : (78 ^ 43 * (78 ^ 43 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 17) (F := 542) (L := (List.replicate 43 2 ++ List.replicate 43 3 ++ List.replicate 43 13 ++ List.replicate 1 7)) (all_prime_of (D := [2, 3, 7, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_44 : (26 ^ 44 * (26 ^ 44 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 415) (L := (List.replicate 44 2 ++ List.replicate 44 13 ++ List.replicate 2 5)) (all_prime_of (D := [2, 5, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_45 : (22 ^ 45 * (22 ^ 45 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 17) (F := 403) (L := (List.replicate 45 2 ++ List.replicate 45 11 ++ List.replicate 3 3)) (all_prime_of (D := [2, 3, 11]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_11) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_46 : (13 ^ 46 * (13 ^ 46 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 342) (L := (List.replicate 46 13 ++ List.replicate 3 2)) (all_prime_of (D := [2, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_47 : (14 ^ 47 * (14 ^ 47 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 359) (L := (List.replicate 47 2 ++ List.replicate 47 7 ++ List.replicate 1 13)) (all_prime_of (D := [2, 7, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_48 : (26 ^ 48 * (26 ^ 48 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 453) (L := (List.replicate 48 2 ++ List.replicate 48 13 ++ List.replicate 2 5)) (all_prime_of (D := [2, 5, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_49 : (140 ^ 49 * (140 ^ 49 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 3) (F := 700) (L := (List.replicate 98 2 ++ List.replicate 49 5 ++ List.replicate 49 7 ++ List.replicate 1 139)) (all_prime_of (D := [2, 5, 7, 139]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_139) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_50 : (21 ^ 50 * (21 ^ 50 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 441) (L := (List.replicate 50 3 ++ List.replicate 50 7 ++ List.replicate 3 2)) (all_prime_of (D := [2, 3, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_51 : (24 ^ 51 * (24 ^ 51 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 469) (L := (List.replicate 153 2 ++ List.replicate 51 3 ++ List.replicate 1 23)) (all_prime_of (D := [2, 3, 23]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_23) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_52 : (16 ^ 52 * (16 ^ 52 - 1) - 1).Prime :=
  of_lchk (P := 4) (Q := 7) (F := 417) (L := (List.replicate 208 2 ++ List.replicate 1 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_53 : (157 ^ 53 * (157 ^ 53 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 2) (F := 775) (L := (List.replicate 53 157 ++ List.replicate 2 2)) (all_prime_of (D := [2, 157]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_157) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_54 : (4 ^ 54 * (4 ^ 54 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 217) (L := (List.replicate 108 2 ++ List.replicate 4 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_55 : (49 ^ 55 * (49 ^ 55 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 13) (F := 619) (L := (List.replicate 110 7 ++ List.replicate 4 2)) (all_prime_of (D := [2, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_56 : (13 ^ 56 * (13 ^ 56 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 416) (L := (List.replicate 56 13 ++ List.replicate 5 2)) (all_prime_of (D := [2, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_57 : (5 ^ 57 * (5 ^ 57 - 1) - 1).Prime :=
  of_lchk (P := 4) (Q := 2) (F := 266) (L := (List.replicate 57 5 ++ List.replicate 2 2)) (all_prime_of (D := [2, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_58 : (123 ^ 58 * (123 ^ 58 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 807) (L := (List.replicate 58 3 ++ List.replicate 58 41 ++ List.replicate 3 2)) (all_prime_of (D := [2, 3, 41]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_41) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_59 : (64 ^ 59 * (64 ^ 59 - 1) - 1).Prime :=
  of_lchk (P := 6) (Q := 17) (F := 709) (L := (List.replicate 354 2 ++ List.replicate 2 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_60 : (16 ^ 60 * (16 ^ 60 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 481) (L := (List.replicate 240 2 ++ List.replicate 2 3)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_61 : (61 ^ 61 * (61 ^ 61 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 2) (F := 725) (L := (List.replicate 61 61 ++ List.replicate 2 2)) (all_prime_of (D := [2, 61]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_61) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_62 : (206 ^ 62 * (206 ^ 62 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 955) (L := (List.replicate 62 2 ++ List.replicate 62 103 ++ List.replicate 1 5)) (all_prime_of (D := [2, 5, 103]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_103) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_63 : (6 ^ 63 * (6 ^ 63 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 327) (L := (List.replicate 63 2 ++ List.replicate 63 3 ++ List.replicate 1 5)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_64 : (76 ^ 64 * (76 ^ 64 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 13) (F := 801) (L := (List.replicate 128 2 ++ List.replicate 64 19 ++ List.replicate 1 3)) (all_prime_of (D := [2, 3, 19]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_19) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_65 : (412 ^ 65 * (412 ^ 65 - 1) - 1).Prime :=
  of_lchk (P := 4) (Q := 7) (F := 1131) (L := (List.replicate 130 2 ++ List.replicate 65 103 ++ List.replicate 1 3)) (all_prime_of (D := [2, 3, 103]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_103) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_66 : (31 ^ 66 * (31 ^ 66 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 655) (L := (List.replicate 66 31 ++ List.replicate 6 2)) (all_prime_of (D := [2, 31]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_31) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_67 : (84 ^ 67 * (84 ^ 67 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 13) (F := 858) (L := (List.replicate 134 2 ++ List.replicate 67 3 ++ List.replicate 67 7 ++ List.replicate 1 83)) (all_prime_of (D := [2, 3, 7, 83]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_83) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_68 : (23 ^ 68 * (23 ^ 68 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 617) (L := (List.replicate 68 23 ++ List.replicate 5 2)) (all_prime_of (D := [2, 23]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_23) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_69 : (24 ^ 69 * (24 ^ 69 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 634) (L := (List.replicate 207 2 ++ List.replicate 69 3 ++ List.replicate 2 23)) (all_prime_of (D := [2, 3, 23]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_23) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_70 : (9 ^ 70 * (9 ^ 70 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 445) (L := (List.replicate 140 3 ++ List.replicate 4 2)) (all_prime_of (D := [2, 3]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_3) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_71 : (471 ^ 71 * (471 ^ 71 - 1) - 1).Prime :=
  of_lchk (P := 6) (Q := 3) (F := 1262) (L := (List.replicate 71 3 ++ List.replicate 71 157 ++ List.replicate 1 2)) (all_prime_of (D := [2, 3, 157]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_157) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_72 : (26 ^ 72 * (26 ^ 72 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 678) (L := (List.replicate 72 2 ++ List.replicate 72 13 ++ List.replicate 2 5)) (all_prime_of (D := [2, 5, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_73 : (422 ^ 73 * (422 ^ 73 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 1275) (L := (List.replicate 73 2 ++ List.replicate 73 211 ++ List.replicate 1 421)) (all_prime_of (D := [2, 211, 421]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_211 | exact pr_421) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_74 : (227 ^ 74 * (227 ^ 74 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 1160) (L := (List.replicate 74 227 ++ List.replicate 3 2)) (all_prime_of (D := [2, 227]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_227) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_75 : (8 ^ 75 * (8 ^ 75 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 3) (F := 451) (L := (List.replicate 225 2 ++ List.replicate 1 7)) (all_prime_of (D := [2, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_76 : (287 ^ 76 * (287 ^ 76 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 19) (F := 1243) (L := (List.replicate 76 7 ++ List.replicate 76 41 ++ List.replicate 7 2)) (all_prime_of (D := [2, 7, 41]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_41) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_77 : (35 ^ 77 * (35 ^ 77 - 1) - 1).Prime :=
  of_lchk (P := 6) (Q := 2) (F := 791) (L := (List.replicate 77 5 ++ List.replicate 77 7 ++ List.replicate 1 2)) (all_prime_of (D := [2, 5, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_78 : (180 ^ 78 * (180 ^ 78 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 1170) (L := (List.replicate 156 2 ++ List.replicate 156 3 ++ List.replicate 78 5 ++ List.replicate 1 179)) (all_prime_of (D := [2, 3, 5, 179]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_179) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_79 : (138 ^ 79 * (138 ^ 79 - 1) - 1).Prime :=
  of_lchk (P := 4) (Q := 11) (F := 1125) (L := (List.replicate 79 2 ++ List.replicate 79 3 ++ List.replicate 79 23 ++ List.replicate 1 137)) (all_prime_of (D := [2, 3, 23, 137]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_23 | exact pr_137) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_80 : (8 ^ 80 * (8 ^ 80 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 481) (L := (List.replicate 240 2 ++ List.replicate 1 7)) (all_prime_of (D := [2, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_81 : (6 ^ 81 * (6 ^ 81 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 7) (F := 420) (L := (List.replicate 81 2 ++ List.replicate 81 3 ++ List.replicate 1 5)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_82 : (80 ^ 82 * (80 ^ 82 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 1038) (L := (List.replicate 328 2 ++ List.replicate 82 5 ++ List.replicate 1 79)) (all_prime_of (D := [2, 5, 79]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_79) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_83 : (120 ^ 83 * (120 ^ 83 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 11) (F := 1148) (L := (List.replicate 249 2 ++ List.replicate 83 3 ++ List.replicate 83 5 ++ List.replicate 1 7)) (all_prime_of (D := [2, 3, 5, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_84 : (359 ^ 84 * (359 ^ 84 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 1427) (L := (List.replicate 84 359 ++ List.replicate 5 2)) (all_prime_of (D := [2, 359]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_359) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_85 : (105 ^ 85 * (105 ^ 85 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 1143) (L := (List.replicate 85 3 ++ List.replicate 85 5 ++ List.replicate 85 7 ++ List.replicate 3 2)) (all_prime_of (D := [2, 3, 5, 7]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_86 : (39 ^ 86 * (39 ^ 86 - 1) - 1).Prime :=
  of_lchk (P := 3) (Q := 7) (F := 911) (L := (List.replicate 86 3 ++ List.replicate 86 13 ++ List.replicate 4 2)) (all_prime_of (D := [2, 3, 13]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_13) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_87 : (261 ^ 87 * (261 ^ 87 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 2) (F := 1398) (L := (List.replicate 174 3 ++ List.replicate 87 29 ++ List.replicate 2 2)) (all_prime_of (D := [2, 3, 29]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_29) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_88 : (235 ^ 88 * (235 ^ 88 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 1388) (L := (List.replicate 88 5 ++ List.replicate 88 47 ++ List.replicate 5 2)) (all_prime_of (D := [2, 5, 47]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_47) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_89 : (154 ^ 89 * (154 ^ 89 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 13) (F := 1295) (L := (List.replicate 89 2 ++ List.replicate 89 7 ++ List.replicate 89 11 ++ List.replicate 2 3)) (all_prime_of (D := [2, 3, 7, 11]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_11) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_90 : (38 ^ 90 * (38 ^ 90 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 23) (F := 946) (L := (List.replicate 90 2 ++ List.replicate 90 19 ++ List.replicate 1 37)) (all_prime_of (D := [2, 19, 37]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_19 | exact pr_37) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_91 : (203 ^ 91 * (203 ^ 91 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 2) (F := 1397) (L := (List.replicate 91 7 ++ List.replicate 91 29 ++ List.replicate 1 2)) (all_prime_of (D := [2, 7, 29]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_7 | exact pr_29) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_92 : (6 ^ 92 * (6 ^ 92 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 477) (L := (List.replicate 92 2 ++ List.replicate 92 3 ++ List.replicate 1 5)) (all_prime_of (D := [2, 3, 5]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_93 : (180 ^ 93 * (180 ^ 93 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 1395) (L := (List.replicate 186 2 ++ List.replicate 186 3 ++ List.replicate 93 5 ++ List.replicate 1 179)) (all_prime_of (D := [2, 3, 5, 179]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_179) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_94 : (198 ^ 94 * (198 ^ 94 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 7) (F := 1436) (L := (List.replicate 94 2 ++ List.replicate 188 3 ++ List.replicate 94 11 ++ List.replicate 1 197)) (all_prime_of (D := [2, 3, 11, 197]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_197) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_95 : (114 ^ 95 * (114 ^ 95 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 1300) (L := (List.replicate 95 2 ++ List.replicate 95 3 ++ List.replicate 95 19 ++ List.replicate 1 113)) (all_prime_of (D := [2, 3, 19, 113]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_19 | exact pr_113) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_96 : (47 ^ 96 * (47 ^ 96 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 11) (F := 1068) (L := (List.replicate 96 47 ++ List.replicate 9 2)) (all_prime_of (D := [2, 47]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact pr_2 | exact pr_47) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_97 : (406 ^ 97 * (406 ^ 97 - 1) - 1).Prime :=
  of_lchk (P := 2) (Q := 11) (F := 1683) (L := (List.replicate 97 2 ++ List.replicate 97 7 ++ List.replicate 97 29 ++ List.replicate 4 3)) (all_prime_of (D := [2, 3, 7, 29]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_29) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_98 : (95 ^ 98 * (95 ^ 98 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 1289) (L := (List.replicate 98 5 ++ List.replicate 98 19 ++ List.replicate 6 2)) (all_prime_of (D := [2, 5, 19]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_5 | exact pr_19) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_99 : (44 ^ 99 * (44 ^ 99 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 3) (F := 1082) (L := (List.replicate 198 2 ++ List.replicate 99 11 ++ List.replicate 1 43)) (all_prime_of (D := [2, 11, 43]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_11 | exact pr_43) (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem pn_100 : (108 ^ 100 * (108 ^ 100 - 1) - 1).Prime :=
  of_lchk (P := 1) (Q := 7) (F := 1352) (L := (List.replicate 200 2 ++ List.replicate 300 3 ++ List.replicate 1 107)) (all_prime_of (D := [2, 3, 107]) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact pr_2 | exact pr_3 | exact pr_107) (by decide +kernel)) (by decide +kernel)


theorem all : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ k : ℕ, (k ^ n * (k ^ n - 1) - 1).Prime := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, pn_1⟩
  · exact ⟨3, pn_2⟩
  · exact ⟨3, pn_3⟩
  · exact ⟨5, pn_4⟩
  · exact ⟨4, pn_5⟩
  · exact ⟨3, pn_6⟩
  · exact ⟨3, pn_7⟩
  · exact ⟨19, pn_8⟩
  · exact ⟨4, pn_9⟩
  · exact ⟨9, pn_10⟩
  · exact ⟨45, pn_11⟩
  · exact ⟨7, pn_12⟩
  · exact ⟨15, pn_13⟩
  · exact ⟨7, pn_14⟩
  · exact ⟨5, pn_15⟩
  · exact ⟨5, pn_16⟩
  · exact ⟨44, pn_17⟩
  · exact ⟨9, pn_18⟩
  · exact ⟨4, pn_19⟩
  · exact ⟨3, pn_20⟩
  · exact ⟨84, pn_21⟩
  · exact ⟨62, pn_22⟩
  · exact ⟨128, pn_23⟩
  · exact ⟨5, pn_24⟩
  · exact ⟨4, pn_25⟩
  · exact ⟨90, pn_26⟩
  · exact ⟨16, pn_27⟩
  · exact ⟨37, pn_28⟩
  · exact ⟨15, pn_29⟩
  · exact ⟨11, pn_30⟩
  · exact ⟨311, pn_31⟩
  · exact ⟨15, pn_32⟩
  · exact ⟨295, pn_33⟩
  · exact ⟨72, pn_34⟩
  · exact ⟨3, pn_35⟩
  · exact ⟨3, pn_36⟩
  · exact ⟨242, pn_37⟩
  · exact ⟨331, pn_38⟩
  · exact ⟨126, pn_39⟩
  · exact ⟨64, pn_40⟩
  · exact ⟨152, pn_41⟩
  · exact ⟨11, pn_42⟩
  · exact ⟨78, pn_43⟩
  · exact ⟨26, pn_44⟩
  · exact ⟨22, pn_45⟩
  · exact ⟨13, pn_46⟩
  · exact ⟨14, pn_47⟩
  · exact ⟨26, pn_48⟩
  · exact ⟨140, pn_49⟩
  · exact ⟨21, pn_50⟩
  · exact ⟨24, pn_51⟩
  · exact ⟨16, pn_52⟩
  · exact ⟨157, pn_53⟩
  · exact ⟨4, pn_54⟩
  · exact ⟨49, pn_55⟩
  · exact ⟨13, pn_56⟩
  · exact ⟨5, pn_57⟩
  · exact ⟨123, pn_58⟩
  · exact ⟨64, pn_59⟩
  · exact ⟨16, pn_60⟩
  · exact ⟨61, pn_61⟩
  · exact ⟨206, pn_62⟩
  · exact ⟨6, pn_63⟩
  · exact ⟨76, pn_64⟩
  · exact ⟨412, pn_65⟩
  · exact ⟨31, pn_66⟩
  · exact ⟨84, pn_67⟩
  · exact ⟨23, pn_68⟩
  · exact ⟨24, pn_69⟩
  · exact ⟨9, pn_70⟩
  · exact ⟨471, pn_71⟩
  · exact ⟨26, pn_72⟩
  · exact ⟨422, pn_73⟩
  · exact ⟨227, pn_74⟩
  · exact ⟨8, pn_75⟩
  · exact ⟨287, pn_76⟩
  · exact ⟨35, pn_77⟩
  · exact ⟨180, pn_78⟩
  · exact ⟨138, pn_79⟩
  · exact ⟨8, pn_80⟩
  · exact ⟨6, pn_81⟩
  · exact ⟨80, pn_82⟩
  · exact ⟨120, pn_83⟩
  · exact ⟨359, pn_84⟩
  · exact ⟨105, pn_85⟩
  · exact ⟨39, pn_86⟩
  · exact ⟨261, pn_87⟩
  · exact ⟨235, pn_88⟩
  · exact ⟨154, pn_89⟩
  · exact ⟨38, pn_90⟩
  · exact ⟨203, pn_91⟩
  · exact ⟨6, pn_92⟩
  · exact ⟨180, pn_93⟩
  · exact ⟨198, pn_94⟩
  · exact ⟨114, pn_95⟩
  · exact ⟨47, pn_96⟩
  · exact ⟨406, pn_97⟩
  · exact ⟨95, pn_98⟩
  · exact ⟨44, pn_99⟩
  · exact ⟨108, pn_100⟩

end A101406H1

theorem OMA.solution : OMA.R_oeis_a101406_R1.H1 := A101406H1.all
