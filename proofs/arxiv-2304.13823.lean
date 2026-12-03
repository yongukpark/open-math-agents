import OMAStatements.S_arxiv_2304_13823
import Mathlib

open OMA.S_arxiv_2304_13823 in

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k _ hk b
  refine ⟨?_, ?_⟩
  · intro hD
    have hk1 : 1 < k := by omega
    have hval0 : ((0 : Fin k) : ℕ) = 0 := by
      first
        | exact Fin.val_zero k
        | exact Nat.zero_mod k
        | simp
    have hval1 : ((1 : Fin k) : ℕ) = 1 := by
      first
        | exact Nat.mod_eq_of_lt hk1
        | (rw [Fin.val_one'', Nat.mod_eq_of_lt hk1])
    have hadd1 : ∀ a : Fin k, (a:ℕ) + 1 < k → ((a + 1 : Fin k) : ℕ) = (a:ℕ) + 1 := by
      intro a ha
      rw [Fin.val_add, hval1, Nat.mod_eq_of_lt ha]
    have hlast : ∀ a : Fin k, (a:ℕ) + 1 = k → a + 1 = 0 := by
      intro a ha
      apply Fin.ext
      rw [Fin.val_add, hval1, ha, Nat.mod_self, hval0]
    have hvalm : ∀ a : Fin k, a + 1 = 0 → (a:ℕ) = k - 1 := by
      intro a ha
      by_contra hne
      have hlt : (a:ℕ) + 1 < k := by
        have := a.isLt
        omega
      have h1 := hadd1 a hlt
      rw [ha, hval0] at h1
      omega
    have hvals : ∀ a : Fin k, a + 1 ≠ 0 → ((a + 1 : Fin k) : ℕ) = (a:ℕ) + 1 := by
      intro a ha
      apply hadd1
      by_contra hne
      have h2 : (a:ℕ) + 1 = k := by
        have := a.isLt
        omega
      exact ha (hlast a h2)
    have hofNat : ∀ a : Fin k, Fin.ofNat k (a:ℕ) = a :=
      fun a => Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hprod : ∀ i : Fin k, ∏ t ∈ Finset.range k, b (i + 1 + Fin.ofNat k t) = ∏ s, b s := by
      intro i
      rw [← Fin.prod_univ_eq_prod_range (fun t => b (i + 1 + Fin.ofNat k t)) k]
      simp only [hofNat]
      exact Equiv.prod_comp (Equiv.addLeft (i + 1)) b
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hne : i ≠ i + 1 := by
      intro he
      have h2 : i + 1 = i + 0 := by
        rw [add_zero]
        exact he.symm
      have h0 : (1 : Fin k) = 0 := add_left_cancel h2
      have h3 := congrArg Fin.val h0
      rw [hval1, hval0] at h3
      exact one_ne_zero h3
    have hsum : ∑ l, Aloop k b i l * Mloop k b l j
        = Aloop k b i i * Mloop k b i j + Aloop k b i (i + 1) * Mloop k b (i + 1) j := by
      refine Finset.sum_eq_add i (i + 1) hne ?_ (fun h' => absurd (Finset.mem_univ _) h')
        (fun h' => absurd (Finset.mem_univ _) h')
      rintro c - ⟨hc1, hc2⟩
      have h0 : Aloop k b i c = 0 := by
        unfold Aloop
        rw [if_neg hc1, if_neg hc2]
      rw [h0, zero_mul]
    have hA1 : Aloop k b i i = b i := if_pos rfl
    have hA2 : Aloop k b i (i + 1) = 1 := by
      unfold Aloop
      rw [if_neg (Ne.symm hne), if_pos rfl]
    rw [hsum, hA1, hA2, one_mul]
    unfold Mloop
    have e1 : (i + 1 - 1 - j : Fin k) = (i - 1 - j) + 1 := by abel
    have e2 : (j - i : Fin k) = (j - (i + 1)) + 1 := by abel
    by_cases hij : i = j
    · subst hij
      have ha : (i - 1 - i : Fin k) + 1 = 0 := by abel
      have hc : (i - (i + 1) : Fin k) + 1 = 0 := by abel
      have hva := hvalm _ ha
      have hvc := hvalm _ hc
      have h0 : ((i - i : Fin k) : ℕ) = 0 := by rw [sub_self, hval0]
      have h0' : ((i + 1 - 1 - i : Fin k) : ℕ) = 0 := by
        have h4 : (i + 1 - 1 - i : Fin k) = 0 := by abel
        rw [h4, hval0]
      rw [h0, h0', hva, hvc, Finset.prod_range_zero, pow_zero, one_mul, mul_one, if_pos rfl]
      have hsplit : ∏ t ∈ Finset.range (k - 1 + 1), b (i + 1 + Fin.ofNat k t) = ∏ s, b s := by
        rw [show k - 1 + 1 = k from by omega]
        exact hprod i
      rw [Finset.prod_range_succ] at hsplit
      have hx : ((Fin.ofNat k (k - 1) : Fin k) : ℕ) = k - 1 := Nat.mod_eq_of_lt (by omega)
      have hx1 : (Fin.ofNat k (k - 1) : Fin k) + 1 = 0 := hlast _ (by rw [hx]; omega)
      have hxi : i + 1 + Fin.ofNat k (k - 1) = i := by
        rw [add_assoc, add_comm 1 (Fin.ofNat k (k - 1)), hx1, add_zero]
      rw [hxi] at hsplit
      rw [← mul_div_assoc, ← add_div, mul_comm, hsplit, div_self hD]
    · have ha : (i - 1 - j : Fin k) + 1 ≠ 0 := by
        intro h
        apply hij
        have h5 : (i - 1 - j : Fin k) + 1 = i - j := by abel
        rw [h5] at h
        exact sub_eq_zero.mp h
      have hc : (j - (i + 1) : Fin k) + 1 ≠ 0 := by
        intro h
        apply hij
        have h5 : (j - (i + 1) : Fin k) + 1 = j - i := by abel
        rw [h5] at h
        exact (sub_eq_zero.mp h).symm
      rw [e1, e2, hvals _ ha, hvals _ hc, Finset.prod_range_succ, pow_succ, if_neg hij]
      have hbi : b (j + 1 + Fin.ofNat k ((i - 1 - j : Fin k) : ℕ)) = b i := by
        rw [hofNat]
        congr 1
        abel
      rw [hbi]
      ring
  · intro hb
    have hP : (∏ t, b t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hb t)
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hA1 : ∀ i : Fin k, Achain k b i i = b i := fun i => if_pos rfl
    have hQ1 : ∀ i : Fin k,
        b i * ∏ t ∈ Finset.univ.filter (fun t => t < i ∨ i < t), b t = ∏ t, b t := by
      intro i
      have e : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
        ext t
        simp [lt_or_lt_iff_ne]
      rw [e]
      exact Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)
    have hMdiag : ∀ i : Fin k, Mchain k b i i
        = (∏ t ∈ Finset.univ.filter (fun t => t < i ∨ i < t), b t) / ∏ t, b t := by
      intro i
      unfold Mchain
      rw [if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hMzero : ∀ i j : Fin k, ¬ i ≤ j → Mchain k b i j = 0 := fun i j h => if_neg h
    by_cases h : (i:ℕ) + 1 < k
    · have hne : i ≠ (⟨i + 1, h⟩ : Fin k) := by
        intro he
        have h2 : (i:ℕ) = (i:ℕ) + 1 := congrArg Fin.val he
        omega
      have hsum : ∑ l, Achain k b i l * Mchain k b l j
          = Achain k b i i * Mchain k b i j
            + Achain k b i ⟨i + 1, h⟩ * Mchain k b ⟨i + 1, h⟩ j := by
        refine Finset.sum_eq_add i ⟨i + 1, h⟩ hne ?_ (fun h' => absurd (Finset.mem_univ _) h')
          (fun h' => absurd (Finset.mem_univ _) h')
        rintro c - ⟨hc1, hc2⟩
        have h0 : Achain k b i c = 0 := by
          unfold Achain
          rw [if_neg hc1, if_neg]
          intro hc
          exact hc2 (Fin.ext hc)
        rw [h0, zero_mul]
      have hA2 : Achain k b i ⟨i + 1, h⟩ = 1 := by
        unfold Achain
        rw [if_neg (Ne.symm hne), if_pos rfl]
      rw [hsum, hA1, hA2, one_mul]
      rcases lt_trichotomy i j with hij | hij | hij
      · have hij' : (i:ℕ) < j := hij
        have hle : (⟨i + 1, h⟩ : Fin k) ≤ j := by
          show (i:ℕ) + 1 ≤ j
          omega
        have hQ2 : ∏ t ∈ Finset.univ.filter (fun t : Fin k => t < (⟨i + 1, h⟩ : Fin k) ∨ j < t),
            b t = b i * ∏ t ∈ Finset.univ.filter (fun t : Fin k => t < i ∨ j < t), b t := by
          have e : Finset.univ.filter (fun t : Fin k => t < (⟨i + 1, h⟩ : Fin k) ∨ j < t)
              = insert i (Finset.univ.filter (fun t : Fin k => t < i ∨ j < t)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (ht | ht)
              · have ht' : (t:ℕ) < (i:ℕ) + 1 := ht
                rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h1 | h1
                · exact Or.inr (Or.inl h1)
                · exact Or.inl (Fin.ext h1)
              · exact Or.inr (Or.inr ht)
            · rintro (rfl | ht | ht)
              · left
                show (t:ℕ) < (t:ℕ) + 1
                omega
              · left
                have ht' : (t:ℕ) < i := ht
                show (t:ℕ) < (i:ℕ) + 1
                omega
              · exact Or.inr ht
          rw [e, Finset.prod_insert]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt]
          exact ⟨le_rfl, hij.le⟩
        have hM1 : Mchain k b i j = (-1) ^ ((j:ℕ) - i)
            * (∏ t ∈ Finset.univ.filter (fun t => t < i ∨ j < t), b t) / ∏ t, b t := if_pos hij.le
        have hM2 : Mchain k b ⟨i + 1, h⟩ j = (-1) ^ ((j:ℕ) - ((i:ℕ) + 1))
            * (∏ t ∈ Finset.univ.filter (fun t : Fin k => t < (⟨i + 1, h⟩ : Fin k) ∨ j < t), b t)
              / ∏ t, b t := if_pos hle
        rw [hM1, hM2, hQ2, if_neg hij.ne]
        have he : (j:ℕ) - i = ((j:ℕ) - ((i:ℕ) + 1)) + 1 := by omega
        rw [he, pow_succ]
        ring
      · subst hij
        rw [hMdiag, hMzero ⟨i + 1, h⟩ i (by
          intro hle
          have h3 : (i:ℕ) + 1 ≤ i := hle
          omega), add_zero, if_pos rfl, ← mul_div_assoc, hQ1, div_self hP]
      · have hji : (j:ℕ) < i := hij
        rw [hMzero i j (not_le.mpr hij), hMzero ⟨i + 1, h⟩ j (by
          intro hle
          have h3 : (i:ℕ) + 1 ≤ j := hle
          omega), mul_zero, add_zero, if_neg hij.ne']
    · have hsum : ∑ l, Achain k b i l * Mchain k b l j = Achain k b i i * Mchain k b i j := by
        refine Finset.sum_eq_single i ?_ (fun h' => absurd (Finset.mem_univ _) h')
        rintro c - hc
        have h0 : Achain k b i c = 0 := by
          unfold Achain
          rw [if_neg hc, if_neg]
          intro hc'
          have := c.isLt
          omega
        rw [h0, zero_mul]
      rw [hsum, hA1]
      rcases lt_trichotomy i j with hij | hij | hij
      · exfalso
        have hij' : (i:ℕ) < j := hij
        have := j.isLt
        omega
      · subst hij
        rw [hMdiag, if_pos rfl, ← mul_div_assoc, hQ1, div_self hP]
      · rw [hMzero i j (not_le.mpr hij), mul_zero, if_neg hij.ne']
