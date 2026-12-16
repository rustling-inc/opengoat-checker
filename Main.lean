import Mathlib

theorem OG.Sf8a1e78d56680f4ef0b43afa258e863f : ∀ (m n : ℕ) (a : ℕ → ℕ), 2 ≤ m → a 0 ≤ 2^n → (∀ r, r+3 ≤ m → 2*a (r+1) ≤ a r) → 2 ≤ a (m-2) → m ≤ n+1 := by
  intro m n a hm init step last
  have inv (i : ℕ) (hi : i+2 ≤ m) : 2^i * a i ≤ 2^n := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (step i (by omega))).trans (ih (by omega))
  have b : 2^(m-2+1) ≤ 2^n := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ last).trans (inv _ (by omega))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
  omega
