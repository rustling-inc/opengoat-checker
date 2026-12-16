import Mathlib

theorem OG.S54be6c0a50e1e74fa31c776ea99e0330 : ∀ (m : ℕ) (p : Fin m → ℕ), (∀ i, p i ≤ 1) → ∀ g : Fin m → ℕ, (∀ i, g i % 2 = p i) → (∑ i, g i) = (∑ i, p i) + 2 * ∑ i, g i / 2 := by
  intro m p hp g h
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← h i,Nat.mod_add_div]
