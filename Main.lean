import Mathlib

theorem OG.S4e6c7e30ac17d880c7eac8505b5bfc38 : ∀ (n : ℕ) (u w : ℕ → ℕ), w 0 = 0 → (∀ i, i+1 ≤ n → u i + w (i+1) ≤ u (i+1) + w i) → u n ≤ u 0 + w n → ∀ i, i+1 ≤ n → u i + w (i+1) = u (i+1) + w i := by
  intro n u w z step endh i h
  have chain (a b : ℕ) (l : a ≤ b) (r : b ≤ n) : u a + w b ≤ u b + w a := by
    induction b, l using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have := step b r
      specialize ih (by omega)
      omega
  have := chain 0 i (by omega) (by omega)
  have := chain (i+1) n h le_rfl
  have := step i h
  omega
