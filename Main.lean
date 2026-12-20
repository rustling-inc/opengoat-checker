import Mathlib

theorem OG.S1f1bdb652903d6cc2dd228eeefc17f6f : let T := fun i j : ℕ ↦ i*i+1+2*j; ∀ i j a b : ℕ, j ≤ i → b ≤ a → (T i j + 1 ≤ T a b ↔ i+1 ≤ a ∨ (i=a ∧ j+1 ≤ b)) := by
  intro T i j a b h k
  unfold T
  rcases lt_trichotomy i a with l|rfl|l
  · have := Nat.mul_self_le_mul_self (show i+1 ≤ a from l)
    constructor <;> intro
    · exact Or.inl l
    · nlinarith
  · omega
  · have := Nat.mul_self_le_mul_self (show a+1 ≤ i from l)
    constructor
    · intro; exfalso; nlinarith
    · omega
