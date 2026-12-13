import Mathlib

theorem OG.S02d493b65e455c284179c9012ff44972 : ∀ (n d m : ℕ) (k b : Fin m → ℕ), 2^d ≤ n → (∑ i, k i) ≤ n → (∀ i, 1 ≤ k i ∧ b i ≤ 2^(k i) ∧ b i + k i ≤ n) → d * (∑ i, b i) ≤ n^2 := by
  intro n d m k b hd hk h
  have bound (i : Fin m) : d * b i ≤ n * k i := by
    obtain ⟨hp,hb,hn⟩ := h i
    by_cases hle : d ≤ k i
    · rw [mul_comm]
      exact Nat.mul_le_mul (by omega) hle
    have aux (t : ℕ) (ht : k i ≤ t) : t * 2^(k i) ≤ 2^t * k i := by
      induction t, ht using Nat.le_induction with
      | base => exact le_of_eq (mul_comm _ _)
      | succ t ht ih =>
        rw [pow_succ]
        have hl := Nat.mul_le_mul_right (2^(k i)) (show 1 ≤ t by omega)
        nlinarith
    exact le_trans (Nat.mul_le_mul_left d hb)
      (le_trans (aux d (by omega)) (Nat.mul_le_mul_right _ hd))
  rw [Finset.mul_sum, pow_two]
  exact le_trans (Finset.sum_le_sum (fun i _ => bound i))
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left n hk)
