import Mathlib

theorem OG.S98c16b15e6cbdc0f945776884618978a : ∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ∀ i k m j l n, R i j → R k l → R m n → i+1 ≤ k → k+1 ≤ m → (l+1 ≤ j ∧ j+1 ≤ n ↔ a+1 ≤ i ∧ i ≤ a+b ∧ a+b+2 ≤ k ∧ k ≤ a+b+c+1 ∧ a+b+c+3 ≤ m) := by
  intro a b c d R i k m j l n h1 h2 h3 u v
  rcases h1 with (⟨x,hx,rfl,rfl⟩|⟨x,hx,rfl,rfl⟩|⟨x,hx,rfl,rfl⟩|⟨x,hx,rfl,rfl⟩) <;>
    rcases h2 with (⟨y,hy,rfl,rfl⟩|⟨y,hy,rfl,rfl⟩|⟨y,hy,rfl,rfl⟩|⟨y,hy,rfl,rfl⟩) <;>
    rcases h3 with (⟨z,hz,rfl,rfl⟩|⟨z,hz,rfl,rfl⟩|⟨z,hz,rfl,rfl⟩|⟨z,hz,rfl,rfl⟩) <;> omega
