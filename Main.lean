import Mathlib

theorem OG.Sd34d9b7ff7ef3629e125d89c3ae1aa46 : ∀ n b s e k : ℕ, n = b+s+e → 250*e ≤ n → 3*s ≤ n+2 → 100 ≤ n → 5*k ≤ 3*b → (3^k * 2^s * 4^e : ℕ)^50 ≤ 2^(49*n) := by
  intro n b s e k h he hs hn hk
  have H : 3^5 ≤ (2:ℕ)^8 := by decide
  have p := Nat.pow_le_pow_left H (10*k)
  rw [← pow_mul,← pow_mul,show 5*(10*k) = k*50 by omega] at p
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
